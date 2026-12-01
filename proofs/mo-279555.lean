import OMAStatements.S_mo_279555



theorem OMA.solution : type_of% @OMA.S_mo_279555.main := by
  intro K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have e : ∀ i j, (M * OMA.S_mo_279555.nilpotent K) i j = (OMA.S_mo_279555.nilpotent K * M) i j :=
        fun i j => congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N i j) h
      simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two] at e
      obtain ⟨⟨-, h01⟩, h10⟩ := e
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h10, h01]
      · intro q hq
        have t0 := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N 0 0) hq
        have t1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N 0 1) hq
        simp at t0 t1
        exact Prod.ext t0.symm t1.symm
    · rintro ⟨p, hp, -⟩
      rw [hp]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_279555.nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have t := congrFun h 0
      simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at t
      have hv : v 1 = 0 := t
      refine ⟨v 0, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [hv]
      · intro a ha
        have t := congrFun ha 0
        simpa using t.symm
    · rintro ⟨a, ha, -⟩
      rw [ha]
      funext i
      fin_cases i <;> simp [OMA.S_mo_279555.nilpotent, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · intro v
    constructor
    · intro h
      have t := congrFun h 1
      simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] at t
      have hv : v 0 = 0 := t
      refine ⟨v 1, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [hv]
      · intro a ha
        have t := congrFun ha 1
        simpa using t.symm
    · rintro ⟨a, ha, -⟩
      rw [ha]
      funext j
      fin_cases j <;> simp [OMA.S_mo_279555.nilpotent, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two_of]
    norm_num
