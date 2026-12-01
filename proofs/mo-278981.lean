import OMAStatements.S_mo_278981

open OMA.S_mo_278981

def e (m : ℕ) : Fin m × Fin 2 ≃ Fin m ⊕ Fin m where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun s := match s with | Sum.inl i => (i, 0) | Sum.inr i => (i, 1)
  left_inv := by rintro ⟨i, a⟩; fin_cases a <;> rfl
  right_inv := by rintro (i | i) <;> rfl

theorem W_eq (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.reindex (e m) (e m)) ((Hreal H).map (Complex.ofReal)) =
      Matrix.fromBlocks (fun i j => ((H i j).re : ℂ)) (-fun i j => ((H i j).im : ℂ))
        (fun i j => ((H i j).im : ℂ)) (fun i j => ((H i j).re : ℂ)) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · rfl
  · show (((-(H i j).im : ℝ)) : ℂ) = -(((H i j).im : ℝ) : ℂ)
    push_cast; rfl
  · rfl
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have him : H.det.im = 0 := by
    have h1 : star H.det = H.det := by
      rw [← Matrix.det_conjTranspose, hH.eq]
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith
  set A' : Matrix (Fin m) (Fin m) ℂ := fun i j => ((H i j).re : ℂ) with hA'
  set B' : Matrix (Fin m) (Fin m) ℂ := fun i j => ((H i j).im : ℂ) with hB'
  have hHW : H = A' + Complex.I • B' := by
    ext i j
    show H i j = ((H i j).re : ℂ) + Complex.I * ((H i j).im : ℂ)
    calc H i j = ((H i j).re : ℂ) + ((H i j).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
      _ = ((H i j).re : ℂ) + Complex.I * ((H i j).im : ℂ) := by ring
  have hHc : H.map (starRingEnd ℂ) = A' - Complex.I • B' := by
    ext i j
    show (starRingEnd ℂ) (H i j) = ((H i j).re : ℂ) - Complex.I * ((H i j).im : ℂ)
    have h1 : (starRingEnd ℂ) (H i j) = ((H i j).re : ℂ) - ((H i j).im : ℂ) * Complex.I := by
      rw [Complex.ext_iff]
      simp [Complex.conj_re, Complex.conj_im]
    rw [h1]
    ring
  set W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    (Matrix.reindex (e m) (e m)) ((Hreal H).map (Complex.ofReal)) with hWdef
  have hW : W = Matrix.fromBlocks A' (-B') B' A' := by
    rw [hWdef, hA', hB']; exact W_eq m H
  set Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • 1) 1 (-Complex.I • 1) with hQ
  set D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks H 0 0 (H.map (starRingEnd ℂ)) with hD
  have hQW : Q * W = D * Q := by
    rw [hW, hQ, hD]
    have b1 : (1 : Matrix (Fin m) (Fin m) ℂ) * A' + (Complex.I • 1) * B' = H := by
      rw [hHW]; simp [smul_mul_assoc]
    have b2 : (1 : Matrix (Fin m) (Fin m) ℂ) * (-B') + (Complex.I • 1) * A' = Complex.I • H := by
      rw [hHW, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [one_mul, mul_one, smul_mul_assoc]
      abel
    have b3 : (1 : Matrix (Fin m) (Fin m) ℂ) * A' + (-Complex.I • 1) * B' = H.map (starRingEnd ℂ) := by
      rw [hHc]; simp [smul_mul_assoc, neg_smul]; abel
    have b4 : (1 : Matrix (Fin m) (Fin m) ℂ) * (-B') + (-Complex.I • 1) * A' =
        -Complex.I • (H.map (starRingEnd ℂ)) := by
      rw [hHc, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      simp
      abel
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, b1, b2, b3, b4]
    simp
  have hdQ : Q.det ≠ 0 := by
    rw [hQ, Matrix.det_fromBlocks_one₁₁]
    have h1 : (-Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) - 1 * (Complex.I • 1) =
        (-2 * Complex.I) • 1 := by
      rw [one_mul, ← sub_smul]
      congr 1
      ring
    rw [h1, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by simp [Complex.I_ne_zero])
  have hdet : W.det = D.det := by
    have h1 : Q.det * W.det = D.det * Q.det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hQW]
    rw [mul_comm D.det Q.det] at h1
    exact mul_left_cancel₀ hdQ h1
  have hdetD : D.det = H.det * (H.map (starRingEnd ℂ)).det :=
    Matrix.det_fromBlocks_zero₁₂ _ _ _
  have hmapdet : (H.map (starRingEnd ℂ)).det = star H.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, starRingEnd_apply]
  have hWdet : W.det = ((Hreal H).det : ℂ) := by
    rw [hWdef, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]
    exact (RingHom.map_det (algebraMap ℝ ℂ) (Hreal H)).symm
  have hfinal : ((Hreal H).det : ℂ) = (Complex.normSq H.det : ℂ) := by
    rw [← hWdet, hdet, hdetD, hmapdet, ← starRingEnd_apply, Complex.mul_conj]
  have hre : (Hreal H).det = Complex.normSq H.det := by
    have h2 := congrArg Complex.re hfinal
    rwa [Complex.ofReal_re, Complex.ofReal_re] at h2
  refine ⟨him, ?_⟩
  rw [hre, Complex.normSq_apply, him]
  ring
