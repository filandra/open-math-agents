import OMAStatements.S_mo_315293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315293.main) := by
  intro main
  have hAeq : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 + !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Matrix.add_apply]
  have hns : ¬ (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    intro h
    have h' : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose = !![1, 1; 0, 1] := h
    have t := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h'
    simp [Matrix.transpose_apply] at t
  have hsp : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.Splits := by
    rw [Matrix.charpoly_fin_two]
    have htr : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      simp [Matrix.trace, Fin.sum_univ_two] <;> norm_num
    have hdet : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two_of]
      norm_num
    rw [htr, hdet]
    have h1 : (Polynomial.X - Polynomial.C (1 : ℝ)).Splits := by
      rw [sub_eq_add_neg, ← map_neg]
      exact Polynomial.Splits.X_add_C (-1)
    have hEq : (Polynomial.X : Polynomial ℝ) ^ 2 - Polynomial.C 2 * Polynomial.X +
        Polynomial.C 1 = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 := by
      simp only [map_one, map_ofNat]
      ring
    rw [hEq]
    exact h1.pow 2
  obtain ⟨P, hP⟩ := main 2 !![(1 : ℝ), 1; 0, 1] hns hsp
  set M := P.val * !![(0 : ℝ), 1; 0, 0] * (P⁻¹).val with hM
  have hB : P.val * !![(1 : ℝ), 1; 0, 1] * (P⁻¹).val = 1 + M := by
    rw [hAeq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Units.mul_inv]
  rw [hB] at hP
  -- hP : (1 + M).IsSymm
  have hMsymm : M.IsSymm := by
    have h1 := hP.sub (Matrix.isSymm_one (n := Fin 2))
    rwa [add_sub_cancel_left] at h1
  have hNN : !![(0 : ℝ), 1; 0, 0] * !![(0 : ℝ), 1; 0, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have conj_mul : ∀ a b : Matrix (Fin 2) (Fin 2) ℝ,
      P.val * (a * b) * (P⁻¹).val = (P.val * a * (P⁻¹).val) * (P.val * b * (P⁻¹).val) := by
    intro a b
    simp [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  have conj_zero : (P⁻¹).val * (P.val * !![(0 : ℝ), 1; 0, 0] * (P⁻¹).val) * P.val =
      !![(0 : ℝ), 1; 0, 0] := by
    simp [Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]
  have hMsq : M * M = 0 := by
    rw [hM, ← conj_mul, hNN]
    simp
  have hMne : M ≠ 0 := by
    intro hMz
    rw [← hM, hMz] at conj_zero
    simp at conj_zero
    have t := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) conj_zero
    simp at t
  have hsymm : M 1 0 = M 0 1 := by
    have h' : M.transpose = M := hMsymm
    have t := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h'
    simpa [Matrix.transpose_apply] using t
  have hMmat : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hMmat, hsymm] at hMsq
  have e00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hMsq
  have e11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 1) hMsq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
  rw [← pow_two, ← pow_two, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff] at e00
  rw [← pow_two, ← pow_two, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff] at e11
  have hMzero : M = 0 := by
    rw [hMmat, e00.1, e00.2, hsymm, e00.2, e11.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact hMne hMzero
