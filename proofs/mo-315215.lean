import OMAStatements.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have e1 : (V*A*W)*(V*B*W) = V*(A*B)*W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V (B*W), hWV, Matrix.one_mul]
  have e2 : (V*B*W)*(V*A*W) = V*(B*A)*W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V (A*W), hWV, Matrix.one_mul]
  have cancel : ∀ X : Matrix (Fin n) (Fin n) ℂ, W*(V*X*W)*V = X := by
    intro X
    simp only [Matrix.mul_assoc]
    rw [hWV, Matrix.mul_one, ← Matrix.mul_assoc, hWV, Matrix.one_mul]
  constructor
  · intro h
    have h3 : V*(A*B)*W = V*(B*A)*W := by rw [← e1, ← e2]; exact h
    have h4 := congrArg (fun M => W*M*V) h3
    rw [cancel, cancel] at h4
    exact h4
  · intro h
    rw [e1, e2, h]
