import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  haveI : Fact p.Prime := ⟨hp⟩
  have htr : ∀ y : ZMod p, Algebra.trace (ZMod p) (ZMod p) y = y := by
    intro y
    have h : algebraMap (ZMod p) (ZMod p) y = y := rfl
    have h2 := Algebra.trace_algebraMap (R := ZMod p) (S := ZMod p) y
    rw [h, Module.finrank_self, one_smul] at h2
    exact h2
  simp only [htr]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by rw [h]; exact zero_pow (by omega)⟩
