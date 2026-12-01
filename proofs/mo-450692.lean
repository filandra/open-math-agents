import OMAStatements.S_mo_450692

open OMA.S_mo_450692
open scoped Matrix.Norms.Operator NNReal
open NormedSpace BigOperators

/-! ## det of exp of a traceless 2×2 matrix is 1 -/

lemma det_exp_smul_of_trace_zero (z : M) (hz : z.trace = 0) (t : ℝ) :
    (exp (t • z)).det = 1 := by
  have hstep : ∀ s : ℝ, HasDerivAt (fun u : ℝ => exp (u • z)) (exp (s • z) * z) s :=
    fun s => hasDerivAt_exp_smul_const z s
  have hgderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => (exp (u • z)).det) (z.trace * (exp (s • z)).det) s := by
    intro s
    have hE := hstep s
    have hE1 := hasDerivAt_pi.mp hE
    have h00 := hasDerivAt_pi.mp (hE1 0) 0
    have h01 := hasDerivAt_pi.mp (hE1 0) 1
    have h10 := hasDerivAt_pi.mp (hE1 1) 0
    have h11 := hasDerivAt_pi.mp (hE1 1) 1
    have hd' : HasDerivAt (fun u : ℝ => (exp (u • z)).det)
        ((exp (s • z) * z) 0 0 * (exp (s • z)) 1 1 + (exp (s • z)) 0 0 * (exp (s • z) * z) 1 1
          - ((exp (s • z) * z) 0 1 * (exp (s • z)) 1 0 + (exp (s • z)) 0 1 * (exp (s • z) * z) 1 0)) s := by
      have hEq : (fun u : ℝ => (exp (u • z)).det)
          = fun u => (exp (u • z)) 0 0 * (exp (u • z)) 1 1 - (exp (u • z)) 0 1 * (exp (u • z)) 1 0 := by
        funext u
        exact Matrix.det_fin_two _
      rw [hEq]
      exact (h00.mul h11).sub (h01.mul h10)
    have hident : (exp (s • z) * z) 0 0 * (exp (s • z)) 1 1 + (exp (s • z)) 0 0 * (exp (s • z) * z) 1 1
        - ((exp (s • z) * z) 0 1 * (exp (s • z)) 1 0 + (exp (s • z)) 0 1 * (exp (s • z) * z) 1 0)
        = z.trace * (exp (s • z)).det := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      rw [show z.trace = z 0 0 + z 1 1 from by simp [Matrix.trace, Fin.sum_univ_two]]
      ring
    rw [hident] at hd'
    exact hd'
  have hg0 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => (exp (u • z)).det) 0 s := by
    intro s
    have h := hgderiv s
    rw [hz, zero_mul] at h
    exact h
  have hdiff : Differentiable ℝ (fun u : ℝ => (exp (u • z)).det) :=
    fun s => (hg0 s).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun s => (hg0 s).deriv)
  show (exp (t • z)).det = 1
  rw [hconst t 0]
  simp [exp_zero]

/-! ## helper exp facts -/

lemma commute_smul_smul (z : M) (s t : ℝ) : Commute (s • z) (t • z) := by
  show s • z * t • z = t • z * s • z
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

lemma exp_smul_add (z : M) (s t : ℝ) : exp (s • z) * exp (t • z) = exp ((s + t) • z) := by
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute (commute_smul_smul z s t)).symm

lemma exp_smul_neg_mul (z : M) (s : ℝ) : exp ((-s) • z) * exp (s • z) = 1 := by
  calc exp ((-s) • z) * exp (s • z) = exp ((-s) • z + s • z) :=
        (NormedSpace.exp_add_of_commute (commute_smul_smul z (-s) s)).symm
    _ = exp 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
    _ = 1 := exp_zero

lemma commute_exp_smul (z : M) (s : ℝ) : Commute (exp (s • z)) z :=
  (((Commute.refl z).smul_right s).exp_right).symm

lemma E_one (z : M) : E z 1 = exp z := by
  show exp ((1:ℝ) • z) = exp z
  rw [one_smul]

lemma E_neg_one (z : M) : E z (-1) = exp (-z) := by
  show exp (((-1:ℝ)) • z) = exp (-z)
  rw [neg_one_smul]

/-! ## the candidate solution b₂ and its ODE -/

lemma b₂_ode (x y : M) (s : ℝ) :
    HasDerivAt (fun t => E (x+y) t * E x (-t))
      ((E (x+y) s * E x (-s)) * (E x s * y * E x (-s))) s := by
  have h1 : HasDerivAt (fun t => E (x+y) t) (E (x+y) s * (x+y)) s :=
    hasDerivAt_exp_smul_const (x+y) s
  have h2 : HasDerivAt (fun t => E x (-t)) (E x (-s) * (-x)) s := by
    have h : HasDerivAt (fun u : ℝ => exp (u • (-x))) (exp (s • (-x)) * (-x)) s :=
      hasDerivAt_exp_smul_const (-x) s
    have hEq : (fun t : ℝ => E x (-t)) = fun u : ℝ => exp (u • (-x)) := by
      funext t
      show exp ((-t) • x) = exp (t • (-x))
      rw [neg_smul, smul_neg]
    have hder : exp (s • (-x)) * (-x) = E x (-s) * (-x) := by
      show exp (s • (-x)) * (-x) = exp ((-s) • x) * (-x)
      rw [smul_neg, neg_smul]
    rw [hEq, ← hder]
    exact h
  have hmul := h1.mul h2
  have hc : Commute (E x (-s)) x := commute_exp_smul x (-s)
  have hInv : E x (-s) * E x s = 1 := by
    show exp ((-s) • x) * exp (s • x) = 1
    exact exp_smul_neg_mul x s
  have hE2x : E x (-s) * x = x * E x (-s) := hc.eq
  have hid : (E (x+y) s * (x+y)) * E x (-s) + E (x+y) s * (E x (-s) * (-x))
      = (E (x+y) s * E x (-s)) * (E x s * y * E x (-s)) := by
    have hR : (E (x+y) s * E x (-s)) * (E x s * y * E x (-s))
        = E (x+y) s * y * E x (-s) := by
      have hstep : (E (x+y) s * E x (-s)) * (E x s * y * E x (-s))
          = E (x+y) s * (E x (-s) * E x s) * y * E x (-s) := by noncomm_ring
      rw [hstep, hInv, mul_one]
    rw [hR]
    have e1 : E x (-s) * (-x) = -(x * E x (-s)) := by rw [mul_neg, hE2x]
    rw [e1]
    noncomm_ring
  rw [hid] at hmul
  exact hmul

lemma b₂_cocycle (x y : M) (s t : ℝ) :
    E (x+y) (s+t) * E x (-(s+t)) = (E (x+y) s * E x (-s)) * E x s * (E (x+y) t * E x (-t)) * E x (-s) := by
  show exp ((s+t) • (x+y)) * exp ((-(s+t)) • x)
    = (exp (s • (x+y)) * exp ((-s) • x)) * exp (s • x) * (exp (t • (x+y)) * exp ((-t) • x)) * exp ((-s) • x)
  have h1 : exp ((s+t) • (x+y)) = exp (s • (x+y)) * exp (t • (x+y)) := by
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (commute_smul_smul (x+y) s t)
  have h2 : exp ((-(s+t)) • x) = exp ((-t) • x) * exp ((-s) • x) := by
    rw [exp_smul_add x (-t) (-s)]
    congr 1
    rw [neg_add, add_comm]
  have key : (exp (s • (x+y)) * exp ((-s) • x)) * exp (s • x) = exp (s • (x+y)) := by
    rw [mul_assoc, exp_smul_neg_mul x s, mul_one]
  rw [h1, h2, key]
  noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_450692.main := by
  intro x y hx hy
  have htrxy : (x+y).trace = 0 := by rw [Matrix.trace_add, hx, hy, add_zero]
  have htrx : (-x).trace = 0 := by rw [Matrix.trace_neg, hx, neg_zero]
  -- ODE satisfied by any b with the cocycle
  have hbODE : ∀ b : ℝ → M, HasDerivAt b y 0 →
      (∀ s t, b (s+t) = b s * E x s * b t * E x (-s)) →
      ∀ s : ℝ, HasDerivAt b (b s * (E x s * y * E x (-s))) s := by
    intro b hderiv hcoc s
    have h0 : HasDerivAt (fun t => b (s+t)) (b s * (E x s * y * E x (-s))) 0 := by
      have hEq : (fun t => b (s+t)) = fun t => (b s * E x s) * b t * E x (-s) :=
        funext fun t => hcoc s t
      rw [hEq]
      have h := (hderiv.const_mul (b s * E x s)).mul_const (E x (-s))
      have h' : (b s * E x s * y) * E x (-s) = b s * (E x s * y * E x (-s)) := by noncomm_ring
      rw [h'] at h
      exact h
    have hinner : HasDerivAt (fun t : ℝ => t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun u => b (s+u)) (b s * (E x s * y * E x (-s))) (s - s) := by
      simpa using h0
    have hcomp : HasDerivAt ((fun u => b (s+u)) ∘ (fun t => t - s))
        ((1:ℝ) • (b s * (E x s * y * E x (-s)))) s :=
      HasDerivAt.scomp (h := fun t : ℝ => t - s) s h0' hinner
    have hEq2 : ((fun u => b (s+u)) ∘ (fun t => t - s)) = b := by
      funext t
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [hEq2] at hcomp
    simpa using hcomp
  -- continuity / Lipschitz bound for A t = E x t * y * E x (-t) on [0,1]
  have hAcont : ContinuousOn (fun t : ℝ => ‖E x t * y * E x (-t)‖₊) (Set.Icc (0:ℝ) 1) := by
    have hc : Continuous fun t : ℝ => E x t * y * E x (-t) := by
      show Continuous fun t : ℝ => exp (t • x) * y * exp ((-t) • x)
      exact ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
        (exp_continuous.comp ((continuous_id.neg).smul continuous_const))
    exact (continuous_nnnorm.comp hc).continuousOn
  obtain ⟨tstar, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hAcont
  set K : ℝ≥0 := ‖E x tstar * y * E x (-tstar)‖₊ with hKdef
  have hKbound : ∀ t ∈ Set.Ico (0:ℝ) 1, ‖E x t * y * E x (-t)‖₊ ≤ K :=
    fun t ht => hmax ⟨ht.1, ht.2.le⟩
  have hlip : ∀ t ∈ Set.Ico (0:ℝ) 1,
      LipschitzOnWith K (fun u : M => u * (E x t * y * E x (-t))) Set.univ := by
    intro t ht
    have h1 : LipschitzWith ‖E x t * y * E x (-t)‖₊ (fun u : M => u * (E x t * y * E x (-t))) := by
      refine LipschitzWith.of_dist_le_mul fun u u' => ?_
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul]
      calc ‖(u - u') * (E x t * y * E x (-t))‖
          ≤ ‖u - u'‖ * ‖E x t * y * E x (-t)‖ := norm_mul_le _ _
        _ = ↑(‖E x t * y * E x (-t)‖₊) * ‖u - u'‖ := by
            have hc : (‖E x t * y * E x (-t)‖₊ : ℝ) = ‖E x t * y * E x (-t)‖ := by simp
            rw [hc, mul_comm]
    exact (h1.weaken (hKbound t ht)).lipschitzOnWith
  have hcontb₂ : Continuous fun t : ℝ => E (x+y) t * E x (-t) := by
    show Continuous fun t : ℝ => exp (t • (x+y)) * exp ((-t) • x)
    exact (exp_continuous.comp (continuous_id.smul continuous_const)).mul
      (exp_continuous.comp ((continuous_id.neg).smul continuous_const))
  ext v
  constructor
  · rintro ⟨b, hb0, hdet, hderiv, hcoc, hb1⟩
    have hODE := hbODE b hderiv hcoc
    have hdiff : Differentiable ℝ b := fun s => (hODE s).differentiableAt
    have hcontb : ContinuousOn b (Set.Icc (0:ℝ) 1) := hdiff.continuous.continuousOn
    have hunique := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := 1)
      (v := fun t u => u * (E x t * y * E x (-t))) (s := fun _ => Set.univ) (f := b)
      (g := fun t => E (x+y) t * E x (-t)) (K := K)
      hlip
      hcontb
      (fun t ht => (hODE t).hasDerivWithinAt)
      (fun _ _ => trivial)
      hcontb₂.continuousOn
      (fun t ht => (b₂_ode x y t).hasDerivWithinAt)
      (fun _ _ => trivial)
      (by rw [hb0]; simp [E, exp_zero])
    have h1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    rw [Set.mem_singleton_iff, ← hb1, hunique h1]
    show E (x+y) 1 * E x (-1) = exp (x+y) * exp (-x)
    rw [E_one, E_neg_one]
  · rintro hvv
    rw [Set.mem_singleton_iff] at hvv
    subst hvv
    refine ⟨fun t => E (x+y) t * E x (-t), ?_, ?_, ?_, ?_, ?_⟩
    · show E (x+y) 0 * E x (-0) = 1
      simp [E, exp_zero]
    · intro t
      show (E (x+y) t * E x (-t)).det = 1
      rw [show E (x+y) t = exp (t • (x+y)) from rfl,
          show E x (-t) = exp (t • (-x)) from by
            rw [show E x (-t) = exp ((-t) • x) from rfl, neg_smul, smul_neg]]
      rw [Matrix.det_mul, det_exp_smul_of_trace_zero (x+y) htrxy t,
        det_exp_smul_of_trace_zero (-x) htrx t]
      simp
    · have h := b₂_ode x y 0
      have hsim : (E (x+y) 0 * E x (-0)) * (E x 0 * y * E x (-0)) = y := by
        simp [E, exp_zero]
      rw [hsim] at h
      exact h
    · intro s t
      exact b₂_cocycle x y s t
    · show E (x+y) 1 * E x (-1) = exp (x+y) * exp (-x)
      rw [E_one, E_neg_one]
