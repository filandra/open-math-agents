import OMAStatements.S_arxiv_2502_00624

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  -- Powers of a strictly lower triangular `m x m` matrix vanish below the `k`-th subdiagonal.
  have nil : ∀ M : Matrix (Fin m) (Fin m) K, (∀ i j, i ≤ j → M i j = 0) → M ^ m = 0 := by
    intro M hM
    have aux : ∀ k : ℕ, ∀ i j : Fin m, (i : ℕ) < (j : ℕ) + k → (M ^ k) i j = 0 := by
      intro k
      induction k with
      | zero =>
          intro i j hij
          have hne : i ≠ j := by
            intro h
            subst h
            omega
          rw [pow_zero, Matrix.one_apply_ne hne]
      | succ k ih =>
          intro i j hij
          rw [pow_succ, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro l _
          by_cases hl : (i : ℕ) < (l : ℕ) + k
          · rw [ih i l hl, zero_mul]
          · have hlj : l ≤ j := by
              have : (l : ℕ) ≤ (j : ℕ) := by omega
              exact Fin.le_iff_val_le_val.mpr this
            rw [hM l j hlj, mul_zero]
    ext i j
    exact aux m i j (by omega)
  -- Finite geometric series: if `M ^ m = 0` then the Neumann sum inverts `1 + M`.
  have geom : ∀ M : Matrix (Fin m) (Fin m) K, M ^ m = 0 →
      (∑ k ∈ Finset.range m, (-M) ^ k) * (1 + M) = 1 := by
    intro M hM
    have hneg : (-M) ^ m = 0 := by rw [neg_pow, hM, mul_zero]
    have h1 : (∑ k ∈ Finset.range m, (-M) ^ k) * (1 - (-M)) = 1 - (-M) ^ m :=
      geom_sum_mul_neg _ _
    rw [hneg, sub_zero] at h1
    have h2 : (1 : Matrix (Fin m) (Fin m) K) - (-M) = 1 + M := by rw [sub_neg_eq_add]
    rw [h2] at h1
    exact h1
  have hnil : L ^ m = 0 := nil L hL
  have hkey := geom L hnil
  have hu : IsUnit (diagonal d) :=
    Matrix.isUnit_diagonal.mpr ((Pi.isUnit_iff).mpr fun i => isUnit_iff_ne_zero.mpr (hd i))
  have hDD : diagonal d * (diagonal d)⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel _ hu
  have hDinvD : (diagonal d)⁻¹ * diagonal d = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel _ hu
  have hM : ∀ i j, i ≤ j → (((diagonal d)⁻¹ * L) i j) = 0 := by
    intro i j hij
    have h1 : (diagonal d * ((diagonal d)⁻¹ * L)) i j = L i j := by
      rw [← mul_assoc, hDD, one_mul]
    rw [Matrix.diagonal_mul, hL i j hij] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (hd i)
    · exact h
  have hnilM : ((diagonal d)⁻¹ * L) ^ m = 0 := nil _ hM
  have hkeyM := geom ((diagonal d)⁻¹ * L) hnilM
  have hDL : diagonal d + L = diagonal d * (1 + ((diagonal d)⁻¹ * L)) := by
    rw [mul_add, mul_one, ← mul_assoc, hDD, one_mul]
  have hfinal :
      (∑ k ∈ Finset.range m, (-((diagonal d)⁻¹ * L)) ^ k) * (diagonal d)⁻¹ * (diagonal d + L) = 1 := by
    rw [hDL, mul_assoc, ← mul_assoc ((diagonal d)⁻¹) (diagonal d) (1 + (diagonal d)⁻¹ * L),
      hDinvD, one_mul, hkeyM]
  exact ⟨Matrix.inv_eq_left_inv hkey, Matrix.inv_eq_left_inv hfinal⟩
