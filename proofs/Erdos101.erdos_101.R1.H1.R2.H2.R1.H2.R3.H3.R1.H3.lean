-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1.H3
-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R3.H3.R1.H3)

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1.H3 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[1, 1], fun p hp => ⟨p 1, ?_⟩⟩
  have hc := h p hp
  ext i
  fin_cases i
  · simp
    linarith
  · simp
