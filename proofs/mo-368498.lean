import OMAStatements.S_mo_368498

open OMA.S_mo_368498

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨?_, ?_⟩
  · decide
  · intro htu
    have h := htu 3 ![3, 4, 5] (fun i : Fin 3 => i) (by decide) (by decide)
    have hdet : (inc.submatrix ![3, 4, 5] (fun i : Fin 3 => i)).det = -2 := by decide
    rw [hdet] at h
    rcases h with ⟨s, hs⟩
    cases s <;> norm_num at hs
