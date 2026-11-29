import Mathlib

/-!
# OEIS A400520: the conjecture a(n) > 0 holds

A400520 (Ratushnyak, Nov 2026): a(n) is the least multiplier k such that either n*k or n*k+1 is a
square, and either n*k or n*k+1 is a triangular number, or -1 if no such k exists.
Conjecture (OEIS comment): a(n) > 0, i.e. such a k >= 1 always exists.

Proof: (x, r) = (1, 0), (3, 1), (17, 6), (99, 35), ... with (x, r) -> (3x + 8r, x + 3r) satisfies
x^2 = 8 r^2 + 1, so r^2 = t(t+1)/2 with t = (x-1)/2 is square and triangular (A001110).
Modulo n the step is an invertible linear map, so the orbit of (1, 0) is periodic and returns to
(1, 0); hence n | r_P for some P >= 1, and k = r_P^2 / n works.

Author: Claude Opus 5.5 (claude-opus-5-5), directed by GitHub user alchemist2014, 2026-11-29.
-/

namespace A400520

/-- Pell pairs (x, r) with x^2 - 8 r^2 = 1. -/
def xr : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => (3 * (xr m).1 + 8 * (xr m).2, (xr m).1 + 3 * (xr m).2)

lemma pell (m : ℕ) : (xr m).1 ^ 2 = 8 * (xr m).2 ^ 2 + 1 := by
  induction m with
  | zero => simp [xr]
  | succ m ih => simp only [xr]; nlinarith [ih]

lemma x_odd (m : ℕ) : (xr m).1 % 2 = 1 := by
  induction m with
  | zero => simp [xr]
  | succ m ih => simp only [xr]; omega

lemma r_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (xr m).2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have := x_odd j
  simp only [xr]; omega

/-- r^2 is a triangular number. -/
lemma r_sq_triangular (m : ℕ) : ∃ t, (xr m).2 ^ 2 = t * (t + 1) / 2 := by
  refine ⟨(xr m).1 / 2, ?_⟩
  have hp := pell m
  have ho := x_odd m
  set x := (xr m).1
  set r := (xr m).2
  have hx : x = 2 * (x / 2) + 1 := by omega
  set t := x / 2
  have h2 : t * (t + 1) = 2 * r ^ 2 := by rw [hx] at hp; nlinarith [hp]
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The step map modulo n, as a permutation. -/
def σ (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (3 * p.1 + 8 * p.2, p.1 + 3 * p.2)
  invFun p := (3 * p.1 - 8 * p.2, -p.1 + 3 * p.2)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

lemma cast_xr (n m : ℕ) : (((xr m).1 : ZMod n), ((xr m).2 : ZMod n)) = (σ n ^ m) (1, 0) := by
  induction m with
  | zero => simp [xr]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    simp [xr, σ]

/-- Every positive n divides some r_P with P >= 1. -/
lemma exists_dvd (n : ℕ) (hn : 1 ≤ n) : ∃ P, 1 ≤ P ∧ n ∣ (xr P).2 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨orderOf (σ n), orderOf_pos _, ?_⟩
  have h := cast_xr n (orderOf (σ n))
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.snd h)

/-- **A400520: the conjecture a(n) > 0 is true.** For every n there is k ≥ 1 with
(n*k or n*k+1 a square) and (n*k or n*k+1 triangular); here n*k itself is both. -/
theorem conjecture (n : ℕ) :
    ∃ k, 1 ≤ k ∧ (IsSquare (n * k) ∨ IsSquare (n * k + 1)) ∧
      ((∃ t, n * k = t * (t + 1) / 2) ∨ (∃ t, n * k + 1 = t * (t + 1) / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, le_rfl, Or.inl ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
  obtain ⟨P, hP, q, hq⟩ := exists_dvd n hn
  have hr := r_pos P hP
  obtain ⟨t, ht⟩ := r_sq_triangular P
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · rw [hq] at hr; simp at hr
    · exact h
  have hnk : n * (n * q ^ 2) = (xr P).2 ^ 2 := by rw [hq]; ring
  refine ⟨n * q ^ 2, ?_, Or.inl ⟨(xr P).2, by rw [hnk]; ring⟩, Or.inl ⟨t, by rw [hnk, ht]⟩⟩
  have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  nlinarith

end A400520

#print axioms A400520.conjecture
