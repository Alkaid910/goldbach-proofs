import Mathlib

namespace Conjectures.Goldbach

 theorem GlnAbel : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ) (E : ℝ), 0 ≤ E →
    (∀ m ≤ N, |∑ p ∈ ((Finset.range (m+1)).filter Nat.Prime), a p| ≤ E) →
    |∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * b (N-p)| ≤ E * (|b 0| + ∑ i ∈ Finset.range N, |b (i+1) - b i|)) := by
  classical
  intro N a b E hE hA
  let f : ℕ → ℝ := fun i => if Nat.Prime i then a i else 0
  let g : ℕ → ℝ := fun i => b (N - i)
  have hfilter (m : ℕ) :
      (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, a p) =
        ∑ i ∈ Finset.range (m + 1), f i := by
    simp [f, Finset.sum_filter]
  have hsum :
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, a p * b (N - p)) =
        ∑ i ∈ Finset.range (N + 1), f i * g i := by
    simp [f, g, Finset.sum_filter]
  have hparts := Finset.sum_range_by_parts' f g (N + 1)
  have hidentity :
      (∑ i ∈ Finset.range (N + 1), f i * g i) =
        (∑ i ∈ Finset.range (N + 1), f i) * b 0 -
          ∑ i ∈ Finset.range N,
            (∑ j ∈ Finset.range (i + 1), f j) * (b (N - (i + 1)) - b (N - i)) := by
    simpa [g, smul_eq_mul, Nat.add_sub_cancel] using hparts
  rw [hsum, hidentity]
  calc
    |(∑ i ∈ Finset.range (N + 1), f i) * b 0 -
          ∑ i ∈ Finset.range N,
            (∑ j ∈ Finset.range (i + 1), f j) * (b (N - (i + 1)) - b (N - i))|
        ≤ |(∑ i ∈ Finset.range (N + 1), f i) * b 0| +
          |∑ i ∈ Finset.range N,
            (∑ j ∈ Finset.range (i + 1), f j) * (b (N - (i + 1)) - b (N - i))| := by
              exact abs_sub _ _
    _ ≤ E * |b 0| +
          ∑ i ∈ Finset.range N,
            |(∑ j ∈ Finset.range (i + 1), f j) * (b (N - (i + 1)) - b (N - i))| := by
              apply add_le_add
              · rw [abs_mul]
                gcongr
                simpa [hfilter N] using hA N (le_refl N)
              · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ E * |b 0| +
          ∑ i ∈ Finset.range N, E * |b (N - (i + 1)) - b (N - i)| := by
              gcongr with i hi
              rw [abs_mul]
              gcongr
              have hiN : i ≤ N := Nat.le_of_lt (Finset.mem_range.mp hi)
              simpa [hfilter i] using hA i hiN
    _ = E * (|b 0| + ∑ i ∈ Finset.range N, |b (i + 1) - b i|) := by
              have hvar :
                  (∑ i ∈ Finset.range N, |b (N - (i + 1)) - b (N - i)|) =
                    ∑ i ∈ Finset.range N, |b (i + 1) - b i| := by
                rw [← Finset.sum_range_reflect (fun i => |b (N - (i + 1)) - b (N - i)|) N]
                apply Finset.sum_congr rfl
                intro i hi
                have hiN : i < N := Finset.mem_range.mp hi
                have h1 : N - (N - 1 - i + 1) = i := by
                  have hA : N - 1 - i + 1 ≤ N := by omega
                  apply (Nat.sub_eq_iff_eq_add hA).2
                  omega
                have h2 : N - (N - 1 - i) = i + 1 := by
                  have hA : N - 1 - i ≤ N := by omega
                  apply (Nat.sub_eq_iff_eq_add hA).2
                  omega
                rw [h1, h2, abs_sub_comm]
              rw [← Finset.mul_sum, hvar]
              ring

end Conjectures.Goldbach
