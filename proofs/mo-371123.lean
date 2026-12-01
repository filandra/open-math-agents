import OMAStatements.S_mo_371123

open OMA.S_mo_371123
open Set

namespace Aux

/-- Transcript after `n` steps of running `A` on `g`, starting from `tr`. -/
noncomputable def seq (A : Strategy) (g : Input) : Transcript → ℕ → Transcript
  | tr, 0 => tr
  | tr, n+1 => match A (seq A g tr n) with
    | .inl q => (q, response g q) :: seq A g tr n
    | .inr _ => seq A g tr n

lemma seq_succ' (A : Strategy) (g : Input) (tr : Transcript) (n : ℕ) :
    seq A g tr (n+1) = match A (seq A g tr n) with
      | .inl q => (q, response g q) :: seq A g tr n
      | .inr _ => seq A g tr n := rfl

lemma seq_const (A : Strategy) (g : Input) (tr : Transcript) (out : Option I)
    (h : A tr = .inr out) (n : ℕ) : seq A g tr n = tr := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seq_succ', ih, h]

lemma seq_shift (A : Strategy) (g : Input) (tr : Transcript) (n : ℕ) :
    seq A g tr (n+1) = seq A g (seq A g tr 1) n := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih =>
    rw [seq_succ' A g tr (n+1), seq_succ' A g (seq A g tr 1) n, ih]

lemma run_seq (A : Strategy) (g : Input) (n : ℕ) (tr : Transcript) :
    run A g n tr = match A (seq A g tr n) with
      | .inl _ => none
      | .inr out => some out := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih =>
    cases h : A tr with
    | inl q =>
      have hrun : run A g (n+1) tr = run A g n ((q, response g q) :: tr) := by
        simp only [run, h]
      have h0 : seq A g tr 0 = tr := rfl
      have h1 : seq A g tr 1 = (q, response g q) :: tr := by
        rw [seq_succ' A g tr 0, h0, h]
      rw [hrun, ih, seq_shift A g tr n, h1]
    | inr out =>
      have hrun : run A g (n+1) tr = some out := by simp only [run, h]
      rw [hrun, seq_const A g tr out h (n+1), h]

lemma seq_mem (A : Strategy) (g : Input) (n : ℕ) :
    ∀ (tr : Transcript) (p : Query × Option I),
    p ∈ seq A g tr n → p ∈ tr ∨ ∃ q, p = (q, response g q) := by
  induction n with
  | zero => intro tr p h; exact Or.inl h
  | succ n ih =>
    intro tr p h
    rw [seq_succ'] at h
    cases hA : A (seq A g tr n) with
    | inl q =>
      rw [hA] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨q, rfl⟩
      · exact (ih tr p h).imp_right fun ⟨q', hq'⟩ => ⟨q', hq'⟩
    | inr val =>
      rw [hA] at h
      exact (ih tr p h).imp_right fun ⟨q', hq'⟩ => ⟨q', hq'⟩

lemma seq_stable (A : Strategy) (g : Input) (tr : Transcript) (n : ℕ) (out : Option I)
    (h : A (seq A g tr n) = .inr out) : ∀ m, n ≤ m → seq A g tr m = seq A g tr n := by
  intro m
  induction m with
  | zero =>
    intro hmn
    have hn0 : n = 0 := Nat.le_zero.mp hmn
    subst hn0; rfl
  | succ m ih =>
    intro hmn
    by_cases hle : n ≤ m
    · rw [seq_succ', ih hle, h]
    · have hnm : n = m + 1 := by omega
      subst hnm; rfl

lemma run_stable (A : Strategy) (g : Input) (n m : ℕ) (v : Option I)
    (h : run A g n [] = some v) (hmn : n ≤ m) : run A g m [] = some v := by
  rw [run_seq A g n []] at h
  rw [run_seq A g m []]
  cases hA : A (seq A g [] n) with
  | inl q => rw [hA] at h; exact absurd h (by simp)
  | inr out =>
    rw [hA] at h
    have hov : out = v := by simpa using h
    subst hov
    rw [seq_stable A g [] n out hA m hmn, hA]

lemma match_run (A : Strategy) {g g' : Input} (n : ℕ)
    (h : ∀ q r, (q, r) ∈ seq A g [] n → response g' q = r) :
    seq A g' [] n = seq A g [] n ∧ run A g' n [] = run A g n [] := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hn : ∀ q r, (q, r) ∈ seq A g [] n → response g' q = r := by
      intro q r hq
      refine h q r ?_
      rw [seq_succ' A g [] n]
      cases hA : A (seq A g [] n) with
      | inl q0 => exact List.mem_cons_of_mem _ hq
      | inr _ => exact hq
    obtain ⟨hs, hr⟩ := ih hn
    have hseq : seq A g' [] (n+1) = seq A g [] (n+1) := by
      rw [seq_succ' A g' [] n, seq_succ' A g [] n, hs]
      cases hA : A (seq A g [] n) with
      | inl q =>
        have hmem : (q, response g q) ∈ seq A g [] (n+1) := by
          rw [seq_succ' A g [] n, hA]; exact List.mem_cons_self ..
        show (q, response g' q) :: seq A g [] n = (q, response g q) :: seq A g [] n
        rw [h q (response g q) hmem]
      | inr out => rfl
    exact ⟨hseq, by rw [run_seq A g' (n+1) [], run_seq A g (n+1) [], hseq]⟩

end Aux

open Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  intro H
  obtain ⟨A, hA⟩ := H (1/2) (by norm_num) (1/2) (by norm_num)
  -- the identity input
  let g1 : Input := ⟨fun x => x, continuous_id, strictMono_id⟩
  have g1_eval : ∀ x : I, g1.eval x = x := fun x => rfl
  obtain ⟨n, out, hrun, hcorr⟩ := hA g1
  -- the output on the identity must be `none`
  have hout : out = none := by
    cases out with
    | none => rfl
    | some x =>
      exfalso
      have hc : Correct g1 (1/2) (1/2) (some x) = IsWitness g1 (1/2) (1/2) x := rfl
      rw [hc] at hcorr
      obtain ⟨hx, hlt⟩ := hcorr
      rw [g1_eval, g1_eval] at hlt
      linarith
  rw [hout] at hrun hcorr
  -- collect the query points of the transcript
  set tr := seq A g1 [] n with htr
  let qpoint : Query → ℝ := fun q => match q with
    | .forward x => (x:ℝ)
    | .inverse y => (y:ℝ)
  let Q : Finset ℝ := (tr.map fun p => qpoint p.1).toFinset
  have hQ : ∀ p ∈ tr, qpoint p.1 ∈ Q := by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  -- choose the tent center c away from all query points
  have hinf : (Ioo (1/2:ℝ) 1 : Set ℝ).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  obtain ⟨c, hc⟩ := (hinf.sdiff Q.finite_toSet).nonempty
  have hcI : c ∈ Ioo (1/2:ℝ) 1 := by
    have hcc := hc; rw [Set.mem_diff] at hcc; exact hcc.1
  have hcQ : c ∉ (Q : Set ℝ) := by
    have hcc := hc; rw [Set.mem_diff] at hcc; simpa using hcc.2
  have hc1 : (1/2:ℝ) < c := hcI.1
  have hc2 : c < 1 := hcI.2
  -- minimal distance from c to the query points
  obtain ⟨d0, hd0, hd0le⟩ : ∃ d0 : ℝ, 0 < d0 ∧ ∀ q ∈ Q, d0 ≤ |q - c| := by
    by_cases hQne : Q.Nonempty
    · have hne : (Q.image fun q => |q - c|).Nonempty := Finset.image_nonempty.mpr hQne
      refine ⟨(Q.image fun q => |q - c|).min' hne, ?_, ?_⟩
      · have hm := Finset.min'_mem _ hne
        rw [Finset.mem_image] at hm
        obtain ⟨q, hq, hqeq⟩ := hm
        rw [← hqeq]
        refine abs_pos.mpr (sub_ne_zero.mpr fun h => ?_)
        have h_eq : q = c := by linarith
        exact hcQ (by rw [← h_eq]; exact hq)
      · intro q hq
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    · exact ⟨1, one_pos, fun q hq => (hQne ⟨q, hq⟩).elim⟩
  set δ := min d0 (c/2) with hδdef
  have hδpos : 0 < δ := lt_min hd0 (by linarith)
  have hδle : ∀ q ∈ Q, δ ≤ |q - c| := fun q hq => le_trans (min_le_left _ _) (hd0le q hq)
  have hδc : δ ≤ c/2 := min_le_right _ _
  have hδhalf : δ < 1/2 := by linarith
  -- the tent perturbation
  set φ : ℝ → ℝ := fun x => max 0 (δ - |x - c|) with hφdef
  set G : ℝ → ℝ := fun x => x - (1/2) * φ x with hGdef
  have hφnonneg : ∀ x : ℝ, 0 ≤ φ x := fun x => le_max_left _ _
  have hφle : ∀ x : ℝ, φ x ≤ δ := by
    intro x
    simp only [hφdef]
    exact max_le hδpos.le (by linarith [abs_nonneg (x - c)])
  have lip : ∀ x y : ℝ, |φ y - φ x| ≤ |y - x| := by
    intro x y
    have h1 : |φ y - φ x| ≤ |(δ - |y - c|) - (δ - |x - c|)| := by
      simp only [hφdef]
      have hmax : max |(0:ℝ) - 0| |(δ - |y - c|) - (δ - |x - c|)| = |(δ - |y - c|) - (δ - |x - c|)| := by
        have h0 : |(0:ℝ) - 0| = 0 := by rw [sub_self, abs_zero]
        rw [h0, max_eq_right (abs_nonneg _)]
      calc |max 0 (δ - |y - c|) - max 0 (δ - |x - c|)|
          ≤ max |(0:ℝ) - 0| |(δ - |y - c|) - (δ - |x - c|)| := abs_max_sub_max_le_max _ _ _ _
        _ = |(δ - |y - c|) - (δ - |x - c|)| := hmax
    have h2 : |(δ - |y - c|) - (δ - |x - c|)| ≤ |y - x| := by
      have hEq : (δ - |y - c|) - (δ - |x - c|) = |x - c| - |y - c| := by ring
      rw [hEq]
      calc |(|x - c| - |y - c|)| ≤ |(x - c) - (y - c)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |x - y| := by ring
        _ = |y - x| := abs_sub_comm _ _
    exact le_trans h1 h2
  have hGx_nonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ G x := by
    intro x hx0 hx1
    by_cases hφ0 : φ x = 0
    · simp only [hGdef, hφ0]; ring_nf; linarith
    · have hgt : 0 < δ - |x - c| := by
        by_contra hcon
        push_neg at hcon
        exact hφ0 (by simp only [hφdef]; rw [max_eq_left hcon])
      have habs : |x - c| < δ := by linarith
      have hxgt : c - δ < x := by
        have habs' := abs_lt.mp habs; linarith
      simp only [hGdef]
      nlinarith [hφle x, hδc, hxgt, hc1]
  have hGx_le : ∀ x : ℝ, x ≤ 1 → G x ≤ 1 := by
    intro x hx1
    simp only [hGdef]
    nlinarith [hφnonneg x, hx1]
  have hmonoG : ∀ x y : ℝ, x < y → G x < G y := by
    intro x y hxy
    have h3 : |y - x| = y - x := abs_of_pos (by linarith)
    have h4 := abs_le.mp (le_trans (lip x y) (le_of_eq h3))
    have hGdiff : G y - G x = (y - x) - (1/2) * (φ y - φ x) := by simp only [hGdef]; ring
    nlinarith
  -- the perturbed input
  have hφcont : Continuous φ := by
    simp only [hφdef]
    exact Continuous.max continuous_const
      (continuous_const.sub (Continuous.abs (continuous_id.sub continuous_const)))
  have hGcont : Continuous G := by
    simp only [hGdef]
    exact continuous_id.sub (continuous_const.mul hφcont)
  have hcont : Continuous (fun x : I => (⟨G x, ⟨hGx_nonneg x x.2.1 x.2.2, hGx_le x x.2.2⟩⟩ : I)) :=
    Continuous.subtype_mk (hGcont.comp continuous_subtype_val)
      (fun x => ⟨hGx_nonneg x x.2.1 x.2.2, hGx_le x x.2.2⟩)
  let g2 : Input := ⟨fun x => ⟨G x, ⟨hGx_nonneg x x.2.1 x.2.2, hGx_le x x.2.2⟩⟩, hcont,
    by intro x y hxy
       exact hmonoG x y hxy⟩
  have g2_eval : ∀ x : I, (g2.eval x : ℝ) = G (x:ℝ) := fun x => rfl
  have g2_inj : Function.Injective g2.eval := g2.increasing.injective
  have g2_fix : ∀ q : ℝ, q ∈ Q → G q = q := by
    intro q hq
    have hle : δ - |q - c| ≤ 0 := by linarith [hδle q hq]
    simp only [hGdef, hφdef, max_eq_left hle]
    ring
  -- responses of g1
  have resp_g1_inv : ∀ y : I, response g1 (.inverse y) = some y := by
    intro y
    have h : ∃ x : I, g1.eval x = y := ⟨y, g1_eval y⟩
    rw [response, dif_pos h]
    congr 1
    exact Classical.choose_spec h
  -- responses of g2 agree with g1 on query points
  have hresp : ∀ q : Query, qpoint q ∈ Q → response g2 q = response g1 q := by
    intro q hq
    cases q with
    | forward x =>
      have hx : g2.eval x = x := Subtype.ext (by rw [g2_eval]; exact g2_fix (x:ℝ) hq)
      rw [response, response, hx, g1_eval x]
    | inverse y =>
      rw [resp_g1_inv y, response]
      have hfix : g2.eval y = y := Subtype.ext (by rw [g2_eval]; exact g2_fix (y:ℝ) hq)
      have h : ∃ x : I, g2.eval x = y := ⟨y, hfix⟩
      rw [dif_pos h]
      congr 1
      exact g2_inj (Classical.choose_spec h |>.trans hfix.symm)
  -- matching on the transcript
  have hmatch : ∀ q r, (q, r) ∈ seq A g1 [] n → response g2 q = r := by
    intro q r hp
    rw [hresp q (hQ ⟨q, r⟩ hp)]
    rcases seq_mem A g1 n [] (q, r) hp with h0 | ⟨q', hq'⟩
    · simp at h0
    · injection hq' with h1 h2
      rw [h1, h2]
  obtain ⟨hseq, hrun2⟩ := match_run A n hmatch
  rw [hrun] at hrun2
  -- hrun2 : run A g2 n [] = some none
  obtain ⟨n2, out2, hrun3, hcorr2⟩ := hA g2
  have hout2 : out2 = none := by
    by_cases hle : n ≤ n2
    · have hst := run_stable A g2 n n2 none hrun2 hle
      rw [hrun3] at hst
      simpa using hst
    · have hlt : n2 < n := by omega
      have hst := run_stable A g2 n2 n out2 hrun3 (by omega)
      rw [hrun2] at hst
      have hst' : none = out2 := by simpa using hst
      exact hst'.symm
  rw [hout2] at hcorr2
  -- hcorr2 : ∀ x, ¬ IsWitness g2 (1/2) (1/2) x ; but there is a witness
  have hx0mem : (c - 1/2) ∈ (I : Set ℝ) := by
    constructor <;> linarith
  have hwit : IsWitness g2 (1/2) (1/2) ⟨c - 1/2, hx0mem⟩ := by
    refine ⟨by constructor <;> linarith, ?_⟩
    simp only [g2_eval]
    have hGc : G c = c - (1/2) * δ := by
      simp only [hGdef, hφdef, sub_self, abs_zero, sub_zero]
      rw [max_eq_right hδpos.le]
    have hGx0 : G (c - 1/2) = c - 1/2 := by
      simp only [hGdef, hφdef]
      have hEq : δ - |(c - 1/2) - c| = δ - 1/2 := by
        rw [show (c - 1/2) - c = -(1/2) from by ring, abs_neg, abs_of_pos (by norm_num)]
      rw [hEq, max_eq_left (by linarith)]
      ring
    have hcc : (c - 1/2) + 1/2 = c := by ring
    rw [hcc, hGc, hGx0]
    linarith
  exact hcorr2 ⟨c - 1/2, hx0mem⟩ hwit
