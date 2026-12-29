import Mathlib

namespace Conjectures.Goldbach

theorem GlnStability : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ),
    let R := fun f : ℕ → ℝ => ∑ n ∈ (Finset.range (N + 1)), f n * f (N-n)
    (R a - R b)^2 ≤ (∑ n ∈ (Finset.range (N + 1)), (a n - b n)^2) * ∑ n ∈ (Finset.range (N + 1)), (a n + b n)^2) := by
  classical
  intro N a b
  let s : Finset ℕ := Finset.range (N + 1)
  let R : (ℕ → ℝ) → ℝ := fun f => ∑ n ∈ s, f n * f (N-n)
  have hreflect (f : ℕ → ℝ) :
      (∑ n ∈ s, f (N-n)) = ∑ n ∈ s, f n := by
    simpa [s] using (Finset.sum_range_reflect f (N + 1))
  have hrev :
      (∑ n ∈ s, b n * (a (N-n) - b (N-n))) =
        ∑ n ∈ s, b (N-n) * (a n - b n) := by
    let f : ℕ → ℝ := fun n => b n * (a (N-n) - b (N-n))
    calc
      (∑ n ∈ s, b n * (a (N-n) - b (N-n))) = ∑ n ∈ s, f n := by rfl
      _ = ∑ n ∈ s, f (N-n) := (hreflect f).symm
      _ = ∑ n ∈ s, b (N-n) * (a n - b n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnN : n ≤ N := by
          simpa [s] using (Finset.mem_range.mp hn)
        simp [f, Nat.sub_sub_self hnN]
  have hdiff : R a - R b =
      ∑ n ∈ s, (a n - b n) * (a (N-n) + b (N-n)) := by
    dsimp [R]
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ x ∈ s, (a x * a (N-x) - b x * b (N-x))) =
          ∑ x ∈ s, ((a x - b x) * a (N-x) + b x * (a (N-x) - b (N-x))) := by
            apply Finset.sum_congr rfl
            intro n hn
            ring
      _ = (∑ x ∈ s, (a x - b x) * a (N-x)) +
          ∑ x ∈ s, b x * (a (N-x) - b (N-x)) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ x ∈ s, (a x - b x) * a (N-x)) +
          ∑ x ∈ s, b (N-x) * (a x - b x) := by rw [hrev]
      _ = ∑ x ∈ s, (a x - b x) * (a (N-x) + b (N-x)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro n hn
            ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun n => a n - b n) (fun n => a (N-n) + b (N-n))
  have henergy :
      (∑ n ∈ s, (a (N-n) + b (N-n)) ^ 2) =
        ∑ n ∈ s, (a n + b n) ^ 2 := by
    simpa using (hreflect (fun n => (a n + b n)^2))
  change (R a - R b)^2 ≤
    (∑ n ∈ s, (a n - b n)^2) * ∑ n ∈ s, (a n + b n)^2
  rw [hdiff, ← henergy]
  exact hcs

end Conjectures.Goldbach
