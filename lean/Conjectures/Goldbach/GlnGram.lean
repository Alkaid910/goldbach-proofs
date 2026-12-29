import Mathlib

namespace Conjectures.Goldbach

theorem GlnGram : (by
  classical
  exact ∀ (N d : ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ) (M E : ℝ),
    (∀ i j, |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a i p * a j p) - (if i = j then M else 0)| ≤ E) →
    |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (∑ i, c i * a i p)^2) - M * ∑ i, (c i)^2| ≤ E * (∑ i, |c i|)^2) := by
  classical
  intro N d a c M E hgram
  by_cases hd : d = 0
  · subst d
    simp
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let i0 : Fin d := ⟨0, by omega⟩
  have hE : 0 ≤ E := (abs_nonneg _).trans (hgram i0 i0)
  let s : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  have hexpand :
      (∑ p ∈ s, (∑ i, c i * a i p)^2) =
        ∑ i, ∑ j, c i * c j * (∑ p ∈ s, a i p * a j p) := by
    simp only [sq]
    simp_rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have htarget :
      M * ∑ i, (c i)^2 = ∑ i, ∑ j, c i * c j * (if i = j then M else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp
    ring
  rw [hexpand, htarget]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ i, |∑ j, c i * c j * (∑ p ∈ s, a i p * a j p) -
        ∑ j, c i * c j * (if i = j then M else 0)|) ≤
      ∑ i, E * |c i| * (∑ j, |c j|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ j, (c i * c j * (∑ p ∈ s, a i p * a j p) - c i * c j * (if i = j then M else 0))| =
              |∑ j, c i * c j * ((∑ p ∈ s, a i p * a j p) - if i = j then M else 0)| := by
                congr 1
                apply Finset.sum_congr rfl
                intro j hj
                ring
          _ ≤
              ∑ j, |c i * c j * ((∑ p ∈ s, a i p * a j p) - if i = j then M else 0)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, E * |c i| * |c j| := by
                apply Finset.sum_le_sum (s := Finset.univ)
                intro j hj
                rw [abs_mul, abs_mul]
                calc
                  |c i| * |c j| * |(∑ p ∈ s, a i p * a j p) - if i = j then M else 0| ≤
                      |c i| * |c j| * E := by
                        exact mul_le_mul_of_nonneg_left (hgram i j)
                          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  _ = E * |c i| * |c j| := by ring
          _ = E * |c i| * (∑ j, |c j|) := by
                rw [Finset.mul_sum]
    _ = E * (∑ i, |c i|)^2 := by
      rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring


end Conjectures.Goldbach
