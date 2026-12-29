import Mathlib

namespace Conjectures.Goldbach

theorem GlnBarrier : (by
  classical
  exact ∀ (N d : ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ) (u : ℕ → ℝ),
    (∀ i, (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), u p * a i (N-p)) = 0) →
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (if (N-p).Prime then u p else 0))^2 ≤
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), u p ^ 2) * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), ((if (N-p).Prime then (1:ℝ) else 0) - ∑ i, c i * a i (N-p))^2) := by
  classical
  intro N d a c u horth
  let s : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let ind : ℕ → ℝ := fun p => if (N - p).Prime then 1 else 0
  let err : ℕ → ℝ := fun p => ind p - ∑ i, c i * a i (N-p)
  have hlin : (∑ p ∈ s, u p * (∑ i, c i * a i (N-p))) = 0 := by
    calc
      (∑ p ∈ s, u p * (∑ i, c i * a i (N-p))) =
          ∑ i, c i * (∑ p ∈ s, u p * a i (N-p)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [horth i, mul_zero]
  have hreplace : (∑ p ∈ s, u p * ind p) = ∑ p ∈ s, u p * err p := by
    dsimp [err]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hlin, sub_zero]
  have htarget :
      (∑ p ∈ s, (if (N-p).Prime then u p else 0)) = ∑ p ∈ s, u p * ind p := by
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hq : (N-p).Prime <;> simp [ind, hq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u err
  rw [htarget, hreplace]
  simpa [s, err, ind] using hcs

end Conjectures.Goldbach
