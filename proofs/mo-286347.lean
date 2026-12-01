import OMAStatements.S_mo_286347

def g (z : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt := ![![z.re, -z.im], ![z.im, z.re]]

theorem g_one : g 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [g, Zsqrtd.re_one, Zsqrtd.im_one]

theorem g_zero : g 0 = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [g, Zsqrtd.re_zero, Zsqrtd.im_zero]

theorem g_mul (z w : GaussianInt) : g (z * w) = g z * g w := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [g, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem g_add (z w : GaussianInt) : g (z + w) = g z + g w := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.add_apply] <;> simp [g, Zsqrtd.re_add, Zsqrtd.im_add] <;> ring

def f : GaussianInt →+* Matrix (Fin 2) (Fin 2) GaussianInt :=
  { toFun := g, map_one' := g_one, map_zero' := g_zero, map_mul' := g_mul, map_add' := g_add }

theorem OMA.solution : type_of% @OMA.S_mo_286347.main := by
  refine ⟨GaussianInt, inferInstance, inferInstance, 2, f, ?_, ⟨⟨0, 1⟩, ?_⟩⟩
  · intro a b h
    have hre : a.re = b.re := by
      have h0 := congrFun (congrFun h 0) 0
      simpa [f, g] using h0
    have him : a.im = b.im := by
      have h1 := congrFun (congrFun h 0) 1
      simpa [f, g] using h1
    exact Zsqrtd.ext hre him
  · intro hdiag
    have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide)
    simp [f, g] at h01
