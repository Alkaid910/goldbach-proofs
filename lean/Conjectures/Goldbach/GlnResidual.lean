import Mathlib

namespace Conjectures.Goldbach

theorem GlnResidual : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ),
    let r := fun p : ℕ => if (N-p).Prime then (1:ℝ) else 0
    ((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * r p) - ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * b (N-p))^2 ≤
    (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p ^ 2) * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (r p - b (N-p))^2) := by
  classical
  intro N a b
  dsimp
  let s : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let r : ℕ → ℝ := fun p => if (N-p).Prime then 1 else 0
  change ((∑ p ∈ s, a p * r p) - ∑ p ∈ s, a p * b (N-p))^2 ≤
    (∑ p ∈ s, a p ^ 2) * ∑ p ∈ s, (r p - b (N-p))^2
  have hsum :
      (∑ p ∈ s, a p * r p) - ∑ p ∈ s, a p * b (N-p) =
        ∑ p ∈ s, a p * (r p - b (N-p)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hsum]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s a (fun p => r p - b (N-p)))

end Conjectures.Goldbach
