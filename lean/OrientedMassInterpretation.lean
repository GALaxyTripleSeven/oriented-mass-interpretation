module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # 有向質量解釈
Formalization of the oriented mass framework in (1+1), (1+3), and curved spacetimes. -/

open Real Matrix

/-! ## 定義3.2・3.3 基本定義・構造体 -/
@[expose] public section

noncomputable def propVec1D (κ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos κ, Real.sin κ]

noncomputable def propVec3D (κ : ℝ) (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos κ, Real.sin κ * v 0, Real.sin κ * v 1, Real.sin κ * v 2]

noncomputable def orientationCharge (κ : ℝ) : ℝ :=
  if 0 < Real.cos κ then 1 else if Real.cos κ < 0 then -1 else 0

def minkowskiEta1D : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

def minkowskiInner1D (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1

def restFourVel1D : Fin 2 → ℝ :=
  ![1, 0]

noncomputable def fourVel1D (κ : ℝ) : Fin 2 → ℝ :=
  ![1 / Real.cos κ, Real.sin κ / Real.cos κ]

noncomputable def lorentz1D (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Real.cos κ, Real.sin κ / Real.cos κ;
      Real.sin κ / Real.cos κ, 1 / Real.cos κ]

end

/-! ## 定義3.2・3.3 補助補題 -/
@[expose] public section

lemma propVec_unit_sphere_1D (κ : ℝ) :
    (propVec1D κ 0) ^ 2 + (propVec1D κ 1) ^ 2 = 1 := by
  simp [propVec1D]

lemma propVec_unit_sphere_3D (κ : ℝ) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (propVec3D κ v 0) ^ 2 + (propVec3D κ v 1) ^ 2 +
      (propVec3D κ v 2) ^ 2 + (propVec3D κ v 3) ^ 2 = 1 := by
  change Real.cos κ ^ 2 + (Real.sin κ * v 0) ^ 2 +
    (Real.sin κ * v 1) ^ 2 + (Real.sin κ * v 2) ^ 2 = 1
  calc Real.cos κ ^ 2 + (Real.sin κ * v 0) ^ 2 +
        (Real.sin κ * v 1) ^ 2 + (Real.sin κ * v 2) ^ 2
      = Real.cos κ ^ 2 + Real.sin κ ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    _ = Real.cos κ ^ 2 + Real.sin κ ^ 2 := by rw [hv]; ring
    _ = 1 := by linarith [Real.sin_sq_add_cos_sq κ]

lemma orientationCharge_of_pos {κ : ℝ} (h : 0 < Real.cos κ) :
    orientationCharge κ = 1 := by
  simp [orientationCharge, h]

lemma orientationCharge_of_neg {κ : ℝ} (h : Real.cos κ < 0) :
    orientationCharge κ = -1 := by
  have h' : ¬ 0 < Real.cos κ := not_lt.mpr h.le
  simp [orientationCharge, h, h']

lemma orientationCharge_zero : orientationCharge 0 = 1 := by
  simp [orientationCharge]

lemma orientationCharge_pi : orientationCharge Real.pi = -1 := by
  simp [orientationCharge, Real.cos_pi]

lemma orientationCharge_pi_div_two : orientationCharge (Real.pi / 2) = 0 := by
  simp [orientationCharge, Real.cos_pi_div_two]

lemma orientationCharge_neg (κ : ℝ) :
    orientationCharge (-κ) = orientationCharge κ := by
  simp [orientationCharge, Real.cos_neg]

lemma orientationCharge_sq {κ : ℝ} (h : Real.cos κ ≠ 0) :
    (orientationCharge κ) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [orientationCharge_of_neg hneg]
    norm_num
  · rw [orientationCharge_of_pos hpos]
    norm_num

lemma abs_cos_eq_orientationCharge_mul_cos (κ : ℝ) :
    |Real.cos κ| = orientationCharge κ * Real.cos κ := by
  rcases lt_trichotomy (Real.cos κ) 0 with hneg | hzero | hpos
  · rw [orientationCharge_of_neg hneg, abs_of_neg hneg]
    ring
  · rw [hzero]
    simp
  · rw [orientationCharge_of_pos hpos, abs_of_pos hpos]
    ring

lemma orientationCharge_div_abs_cos {κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    orientationCharge κ / |Real.cos κ| = 1 / Real.cos κ := by
  rw [abs_cos_eq_orientationCharge_mul_cos]
  have hεsq : orientationCharge κ ^ 2 = 1 := orientationCharge_sq hcos
  have hεne : orientationCharge κ ≠ 0 := by
    intro h0
    rw [h0] at hεsq
    norm_num at hεsq
  field_simp [hcos, hεne]

lemma fourVel1D_norm {κ : ℝ} (h : Real.cos κ ≠ 0) :
    minkowskiInner1D (fourVel1D κ) (fourVel1D κ) = 1 := by
  simp [minkowskiInner1D, fourVel1D]
  field_simp [h]
  ring_nf
  linarith [Real.sin_sq_add_cos_sq κ]

lemma fourVel1D_zero : fourVel1D 0 = restFourVel1D := by
  ext i
  fin_cases i <;> simp [fourVel1D, restFourVel1D]

lemma fourVel1D_pi : fourVel1D Real.pi = -restFourVel1D := by
  ext i
  fin_cases i <;> simp [fourVel1D, restFourVel1D, Real.cos_pi, Real.sin_pi]

lemma sin_sq_lt_one_of_cos_ne_zero {κ : ℝ} (h : Real.cos κ ≠ 0) :
    Real.sin κ ^ 2 < 1 := by
  have hpos : 0 < Real.cos κ ^ 2 := sq_pos_of_ne_zero h
  linarith [Real.sin_sq_add_cos_sq κ]

lemma one_add_sin_mul_sin_pos {κ₁ κ₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0) :
    0 < 1 + Real.sin κ₁ * Real.sin κ₂ := by
  have hs1 : Real.sin κ₁ ^ 2 < 1 := sin_sq_lt_one_of_cos_ne_zero h₁
  have hs2 : Real.sin κ₂ ^ 2 < 1 := sin_sq_lt_one_of_cos_ne_zero h₂
  have hsq : 0 ≤ (Real.sin κ₁ + Real.sin κ₂) ^ 2 := sq_nonneg _
  nlinarith

lemma vel_add_unit_circle {κ₁ κ₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0) :
    (Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂)) ^ 2 +
    ((Real.sin κ₁ + Real.sin κ₂) / (1 + Real.sin κ₁ * Real.sin κ₂)) ^ 2 = 1 := by
  have hden : 1 + Real.sin κ₁ * Real.sin κ₂ ≠ 0 :=
    (one_add_sin_mul_sin_pos h₁ h₂).ne'
  have hc1 : Real.cos κ₁ ^ 2 = 1 - Real.sin κ₁ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq κ₁]
  have hc2 : Real.cos κ₂ ^ 2 = 1 - Real.sin κ₂ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq κ₂]
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
  calc (Real.cos κ₁ * Real.cos κ₂) ^ 2 + (Real.sin κ₁ + Real.sin κ₂) ^ 2
      = Real.cos κ₁ ^ 2 * Real.cos κ₂ ^ 2 + (Real.sin κ₁ + Real.sin κ₂) ^ 2 := by ring
    _ = (1 - Real.sin κ₁ ^ 2) * (1 - Real.sin κ₂ ^ 2) + (Real.sin κ₁ + Real.sin κ₂) ^ 2 := by
        rw [hc1, hc2]
    _ = (1 + Real.sin κ₁ * Real.sin κ₂) ^ 2 := by ring

end

/-! ## 定理4.1 固有 Lorentz 変換 -/
@[expose] public section

theorem lorentz1D_mulVec_rest (κ : ℝ) :
    (lorentz1D κ).mulVec restFourVel1D = fourVel1D κ := by
  ext i
  fin_cases i <;>
    simp [lorentz1D, restFourVel1D, fourVel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem lorentz1D_preserves_eta {κ : ℝ} (h : Real.cos κ ≠ 0) :
    (lorentz1D κ)ᵀ * minkowskiEta1D * lorentz1D κ = minkowskiEta1D := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lorentz1D, minkowskiEta1D, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [h]
  all_goals ring_nf
  all_goals linarith [Real.sin_sq_add_cos_sq κ]

theorem lorentz1D_det {κ : ℝ} (h : Real.cos κ ≠ 0) :
    (lorentz1D κ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [lorentz1D]
  field_simp [h]
  ring_nf
  linarith [Real.sin_sq_add_cos_sq κ]

theorem lorentz1D_unique {κ : ℝ} (hcos : Real.cos κ ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hvel : M.mulVec restFourVel1D = fourVel1D κ)
    (heta : Mᵀ * minkowskiEta1D * M = minkowskiEta1D)
    (hdet : M.det = 1) :
    M = lorentz1D κ := by
  have hA : M 0 0 = 1 / Real.cos κ := by
    have h0 := congr_fun hvel 0
    simpa [restFourVel1D, fourVel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hC : M 1 0 = Real.sin κ / Real.cos κ := by
    have h1 := congr_fun hvel 1
    simpa [restFourVel1D, fourVel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have h01 : M 0 0 * M 0 1 - M 1 0 * M 1 1 = 0 := by
    have h := Matrix.ext_iff.mpr heta 0 1
    simp [minkowskiEta1D, Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have hB : M 0 1 = M 1 1 * Real.sin κ := by
    rw [hA, hC] at h01
    field_simp [hcos] at h01
    ring_nf at h01 ⊢
    linarith
  have hD : M 1 1 = 1 / Real.cos κ := by
    rw [Matrix.det_fin_two, hA, hC, hB] at hdet
    have hcos_sq : 1 - Real.sin κ ^ 2 = Real.cos κ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq κ]
    have hdet' : M 1 1 * (1 - Real.sin κ ^ 2) = Real.cos κ := by
      field_simp [hcos] at hdet
      ring_nf at hdet ⊢
      linarith
    rw [hcos_sq] at hdet'
    have hmul : (M 1 1 * Real.cos κ - 1) * Real.cos κ = 0 := by
      calc (M 1 1 * Real.cos κ - 1) * Real.cos κ
          = M 1 1 * Real.cos κ ^ 2 - Real.cos κ := by ring
        _ = 0 := by linarith
    have hdc : M 1 1 * Real.cos κ = 1 := by
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact absurd h2 hcos
    field_simp [hcos]
    exact hdc
  have hB' : M 0 1 = Real.sin κ / Real.cos κ := by
    rw [hB, hD]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentz1D, hA, hB', hC, hD]

end

/-! ## 定理4.2 逆変換・反静止系・速度合成則 -/
@[expose] public section

theorem lorentz1D_zero : lorentz1D 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentz1D]

theorem lorentz1D_pi : lorentz1D Real.pi = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentz1D, Real.cos_pi, Real.sin_pi]

theorem lorentz1D_mul_neg {κ : ℝ} (h : Real.cos κ ≠ 0) :
    lorentz1D κ * lorentz1D (-κ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lorentz1D, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  all_goals field_simp [h]
  all_goals ring_nf
  all_goals linarith [Real.sin_sq_add_cos_sq κ]

theorem lorentz1D_neg_mul {κ : ℝ} (h : Real.cos κ ≠ 0) :
    lorentz1D (-κ) * lorentz1D κ = 1 := by
  have h' : Real.cos (-κ) ≠ 0 := by rwa [Real.cos_neg]
  simpa [neg_neg] using lorentz1D_mul_neg h'

theorem lorentz1D_mul_eq_of_vel_add {κ₁ κ₂ κ₁₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hcos : Real.cos κ₁₂ = Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂))
    (hsin : Real.sin κ₁₂ = (Real.sin κ₁ + Real.sin κ₂) / (1 + Real.sin κ₁ * Real.sin κ₂)) :
    lorentz1D κ₂ * lorentz1D κ₁ = lorentz1D κ₁₂ := by
  have hden : 1 + Real.sin κ₁ * Real.sin κ₂ ≠ 0 :=
    (one_add_sin_mul_sin_pos h₁ h₂).ne'
  have hden' : 1 + Real.sin κ₂ * Real.sin κ₁ ≠ 0 := by
    rwa [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lorentz1D, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin]
  all_goals field_simp [h₁, h₂, hden, hden']
  all_goals ring

theorem tan_eq_of_vel_add {κ₁ κ₂ κ₁₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hcos : Real.cos κ₁₂ = Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂))
    (hsin : Real.sin κ₁₂ = (Real.sin κ₁ + Real.sin κ₂) / (1 + Real.sin κ₁ * Real.sin κ₂)) :
    Real.tan κ₁₂ = (Real.sin κ₁ + Real.sin κ₂) / (Real.cos κ₁ * Real.cos κ₂) := by
  have hden : 1 + Real.sin κ₁ * Real.sin κ₂ ≠ 0 :=
    (one_add_sin_mul_sin_pos h₁ h₂).ne'
  have hc12 : Real.cos κ₁ * Real.cos κ₂ ≠ 0 := mul_ne_zero h₁ h₂
  have hcos12 : Real.cos κ₁₂ ≠ 0 := by
    rw [hcos]
    exact div_ne_zero hc12 hden
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos12, hsin, hcos]
  calc (Real.sin κ₁ + Real.sin κ₂) / (1 + Real.sin κ₁ * Real.sin κ₂)
      = (Real.sin κ₁ + Real.sin κ₂) * (Real.cos κ₁ * Real.cos κ₂) /
          ((Real.cos κ₁ * Real.cos κ₂) * (1 + Real.sin κ₁ * Real.sin κ₂)) := by
            rw [mul_comm (Real.sin κ₁ + Real.sin κ₂), mul_div_mul_left _ _ hc12]
    _ = (Real.sin κ₁ + Real.sin κ₂) / (Real.cos κ₁ * Real.cos κ₂) *
          (Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂)) := by
            rw [div_mul_div_comm]

theorem orientationCharge_mul_law {κ₁ κ₂ κ₁₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hcos : Real.cos κ₁₂ = Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂)) :
    orientationCharge κ₁₂ = orientationCharge κ₁ * orientationCharge κ₂ := by
  have hden : 0 < 1 + Real.sin κ₁ * Real.sin κ₂ := one_add_sin_mul_sin_pos h₁ h₂
  rcases lt_or_gt_of_ne h₁ with h1neg | h1pos <;>
  rcases lt_or_gt_of_ne h₂ with h2neg | h2pos
  · have h12pos : 0 < Real.cos κ₁₂ := by
      rw [hcos]
      exact div_pos (mul_pos_of_neg_of_neg h1neg h2neg) hden
    rw [orientationCharge_of_pos h12pos, orientationCharge_of_neg h1neg,
        orientationCharge_of_neg h2neg]
    norm_num
  · have h12neg : Real.cos κ₁₂ < 0 := by
      rw [hcos]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1neg h2pos) hden
    rw [orientationCharge_of_neg h12neg, orientationCharge_of_neg h1neg,
        orientationCharge_of_pos h2pos]
    norm_num
  · have h12neg : Real.cos κ₁₂ < 0 := by
      rw [hcos]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1pos h2neg) hden
    rw [orientationCharge_of_neg h12neg, orientationCharge_of_pos h1pos,
        orientationCharge_of_neg h2neg]
    norm_num
  · have h12pos : 0 < Real.cos κ₁₂ := by
      rw [hcos]
      exact div_pos (mul_pos h1pos h2pos) hden
    rw [orientationCharge_of_pos h12pos, orientationCharge_of_pos h1pos,
        orientationCharge_of_pos h2pos]
    norm_num

lemma exists_unique_angle_of_unit_circle {c s : ℝ} (hunit : c ^ 2 + s ^ 2 = 1) :
    ∃! κ : ℝ, -Real.pi < κ ∧ κ ≤ Real.pi ∧ Real.cos κ = c ∧ Real.sin κ = s := by
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hc1 : -1 ≤ c := by
    rcases lt_or_ge c (-1) with hlt | hge
    · have hmul : 0 < (-1 - c) * (1 - c) := mul_pos (by linarith) (by linarith)
      nlinarith
    · exact hge
  have hc2 : c ≤ 1 := by
    rcases lt_or_ge 1 c with hlt | hge
    · have hmul : 0 < (c - 1) * (c + 1) := mul_pos (by linarith) (by linarith)
      nlinarith
    · exact hge
  have hcos_arccos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
  have hsin_arccos : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have h0_arccos : 0 ≤ Real.arccos c := Real.arccos_nonneg c
  have hpi_arccos : Real.arccos c ≤ Real.pi := Real.arccos_le_pi c
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨Real.arccos c, ⟨by linarith, hpi_arccos, hcos_arccos, ?_⟩, ?_⟩
    · rw [hsin_arccos]
      have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1mc, Real.sqrt_sq hs]
    · intro θ ⟨hθgt, hθle, hθcos, hθsin⟩
      have hθ0 : 0 ≤ θ := by
        rcases lt_or_ge θ 0 with hlt | hge
        · have hsin_pos : 0 < Real.sin (-θ) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_neg, hθsin] at hsin_pos
          linarith
        · exact hge
      rw [← hθcos, Real.arccos_cos hθ0 hθle]
  · have harccos_lt_pi : Real.arccos c < Real.pi := by
      rcases lt_or_eq_of_le hpi_arccos with hlt | heq
      · exact hlt
      · have hc_neg1 : c = -1 := by
          rw [← hcos_arccos, heq, Real.cos_pi]
        rw [hc_neg1] at hunit
        nlinarith
    refine ⟨-Real.arccos c, ⟨by linarith, by linarith, ?_, ?_⟩, ?_⟩
    · rw [Real.cos_neg, hcos_arccos]
    · rw [Real.sin_neg, hsin_arccos]
      have h1mc : 1 - c ^ 2 = (-s) ^ 2 := by
        calc 1 - c ^ 2 = s ^ 2 := by linarith
          _ = (-s) ^ 2 := by ring
      rw [h1mc, Real.sqrt_sq (by linarith)]
      ring
    · intro θ ⟨hθgt, hθle, hθcos, hθsin⟩
      have hθ0 : θ ≤ 0 := by
        rcases lt_or_ge 0 θ with hlt | hge
        · rcases lt_or_eq_of_le hθle with hltpi | heqpi
          · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hlt hltpi
            linarith
          · rw [heqpi, Real.sin_pi] at hθsin
            linarith
        · exact hge
      have hneg : Real.arccos c = -θ := by
        calc Real.arccos c
            = Real.arccos (Real.cos (-θ)) := by rw [Real.cos_neg, hθcos]
          _ = -θ := Real.arccos_cos (by linarith) (by linarith)
      linarith

theorem exists_unique_composite_angle {κ₁ κ₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0) :
    ∃! κ₁₂ : ℝ, -Real.pi < κ₁₂ ∧ κ₁₂ ≤ Real.pi ∧
      Real.cos κ₁₂ = Real.cos κ₁ * Real.cos κ₂ / (1 + Real.sin κ₁ * Real.sin κ₂) ∧
      Real.sin κ₁₂ = (Real.sin κ₁ + Real.sin κ₂) / (1 + Real.sin κ₁ * Real.sin κ₂) :=
  exists_unique_angle_of_unit_circle (vel_add_unit_circle h₁ h₂)

theorem lorentz1D_closure {κ₁ κ₂ : ℝ}
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0) :
    ∃ κ₁₂ : ℝ, Real.cos κ₁₂ ≠ 0 ∧
      lorentz1D κ₂ * lorentz1D κ₁ = lorentz1D κ₁₂ ∧
      orientationCharge κ₁₂ = orientationCharge κ₁ * orientationCharge κ₂ := by
  obtain ⟨κ₁₂, ⟨_, _, hcos, hsin⟩, _⟩ := exists_unique_composite_angle h₁ h₂
  have hden : 1 + Real.sin κ₁ * Real.sin κ₂ ≠ 0 :=
    (one_add_sin_mul_sin_pos h₁ h₂).ne'
  have h₁₂ : Real.cos κ₁₂ ≠ 0 := by
    rw [hcos]
    exact div_ne_zero (mul_ne_zero h₁ h₂) hden
  exact ⟨κ₁₂, h₁₂,
    lorentz1D_mul_eq_of_vel_add h₁ h₂ hcos hsin,
    orientationCharge_mul_law h₁ h₂ hcos⟩

end

/-! ## 定理4.2補足 SO(1,1)への全射性 -/
@[expose] public section

theorem so11_surjective {M : Matrix (Fin 2) (Fin 2) ℝ}
    (heta : Mᵀ * minkowskiEta1D * M = minkowskiEta1D) (hdet : M.det = 1) :
    ∃ κ : ℝ, -Real.pi < κ ∧ κ ≤ Real.pi ∧ Real.cos κ ≠ 0 ∧ M = lorentz1D κ := by
  have h00 : M 0 0 ^ 2 - M 1 0 ^ 2 = 1 := by
    have h1 : (Mᵀ * minkowskiEta1D * M) 0 0 = 1 := by
      simpa [minkowskiEta1D] using Matrix.ext_iff.mpr heta 0 0
    simp [minkowskiEta1D, Matrix.mul_apply, Fin.sum_univ_two] at h1
    linarith
  have hsq : 1 ≤ M 0 0 ^ 2 := by nlinarith [sq_nonneg (M 1 0)]
  have hM00_ne : M 0 0 ≠ 0 := by
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  set c := 1 / M 0 0
  set s := M 1 0 / M 0 0
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]
    field_simp [hM00_ne]
    linarith
  have hc_ne : c ≠ 0 := div_ne_zero one_ne_zero hM00_ne
  obtain ⟨κ, ⟨hκgt, hκle, hκcos, hκsin⟩, _⟩ := exists_unique_angle_of_unit_circle hunit
  have hcos_ne : Real.cos κ ≠ 0 := by rwa [hκcos]
  have hvel : M.mulVec restFourVel1D = fourVel1D κ := by
    ext i
    fin_cases i
    · simp [restFourVel1D, fourVel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hκcos, c]
    · have h1 : (M.mulVec restFourVel1D) 1 = M 1 0 := by
        simp [restFourVel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : fourVel1D κ 1 = M 1 0 := by
        change Real.sin κ / Real.cos κ = M 1 0
        rw [hκcos, hκsin]
        simp only [c, s]
        field_simp [hM00_ne]
      exact h1.trans h2.symm
  exact ⟨κ, hκgt, hκle, hcos_ne, lorentz1D_unique hcos_ne M hvel heta hdet⟩

end

/-! ## 定理4.3 (1+3)次元固有 Lorentz 変換 -/
@[expose] public section

def minkowskiEta3D : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else -1) else 0

def restFourVel3D : Fin 4 → ℝ :=
  ![1, 0, 0, 0]

noncomputable def fourVel3D (κ : ℝ) (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![1 / Real.cos κ, Real.sin κ * v 0 / Real.cos κ,
    Real.sin κ * v 1 / Real.cos κ, Real.sin κ * v 2 / Real.cos κ]

def boost3DAlg (γ s : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => γ
    | ⟨0, _⟩, ⟨j + 1, hj⟩ => γ * s * v ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    | ⟨i + 1, hi⟩, ⟨0, _⟩ => γ * s * v ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        (if i = j then 1 else 0) +
          (γ - 1) * v ⟨i, Nat.lt_of_succ_lt_succ hi⟩ *
            v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

noncomputable def boost3D (κ : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boost3DAlg (1 / |Real.cos κ|) (Real.sin κ) v

noncomputable def lorentz3D (κ : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  orientationCharge κ • boost3D κ v

def spatialRot (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
        R ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

lemma sum_fin3_ite_left (i : Fin 3) (f : Fin 3 → ℝ) :
    (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * f k) = f i := by
  fin_cases i
  all_goals simp

lemma sum_fin3_ite_right (j : Fin 3) (f : Fin 3 → ℝ) :
    (∑ k : Fin 3, f k * (if k = j then (1 : ℝ) else 0)) = f j := by
  fin_cases j
  all_goals simp

lemma sum_fin3_ite_ite (i j : Fin 3) :
    (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  all_goals simp

lemma boost3DAlg_zero_zero (γ s : ℝ) (v : Fin 3 → ℝ) :
    boost3DAlg γ s v 0 0 = γ := rfl

lemma boost3DAlg_zero_succ (γ s : ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    boost3DAlg γ s v 0 j.succ = γ * s * v j := rfl

lemma boost3DAlg_succ_zero (γ s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    boost3DAlg γ s v i.succ 0 = γ * s * v i := rfl

lemma boost3DAlg_succ_succ (γ s : ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) :
    boost3DAlg γ s v i.succ j.succ = (if i = j then 1 else 0) + (γ - 1) * v i * v j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change (if i = j then 1 else 0) + (γ - 1) * v ⟨i, hi⟩ * v ⟨j, hj⟩ = _
  simp only [Fin.mk.injEq]

lemma boost3DAlg_symm (γ s : ℝ) (v : Fin 3 → ℝ) (a b : Fin 4) :
    boost3DAlg γ s v a b = boost3DAlg γ s v b a := by
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rfl
  · rfl
  · rfl
  · simp [boost3DAlg_succ_succ, eq_comm, mul_right_comm]

lemma boost3DAlg_transpose (γ s : ℝ) (v : Fin 3 → ℝ) :
    (boost3DAlg γ s v)ᵀ = boost3DAlg γ s v := by
  ext a b
  exact boost3DAlg_symm γ s v b a

lemma spatialRot_zero_zero (R : Matrix (Fin 3) (Fin 3) ℝ) :
    spatialRot R 0 0 = 1 := rfl

lemma spatialRot_zero_succ (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    spatialRot R 0 j.succ = 0 := by
  rcases j with ⟨j, hj⟩
  rfl

lemma spatialRot_succ_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    spatialRot R i.succ 0 = 0 := by
  rcases i with ⟨i, hi⟩
  rfl

lemma spatialRot_succ_succ (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    spatialRot R i.succ j.succ = R i j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rfl

lemma boost3DAlg_preserves_eta {γ s : ℝ} {v : Fin 3 → ℝ}
    (hγs : γ ^ 2 * s ^ 2 = γ ^ 2 - 1) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (boost3DAlg γ s v)ᵀ * minkowskiEta3D * boost3DAlg γ s v = minkowskiEta3D := by
  have hvsum : (∑ k : Fin 3, v k ^ 2) = 1 := by
    simpa [Fin.sum_univ_three] using hv
  have hL : ∀ a k : Fin 4,
      ((boost3DAlg γ s v)ᵀ * minkowskiEta3D) a k =
        (if k = 0 then (1 : ℝ) else -1) * boost3DAlg γ s v k a := by
    intro a k
    rw [boost3DAlg_transpose, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [minkowskiEta3D, boost3DAlg_symm, mul_comm]
    · intro x _ hxk
      simp [minkowskiEta3D, hxk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have heta : ∀ a b : Fin 4,
      ((boost3DAlg γ s v)ᵀ * minkowskiEta3D * boost3DAlg γ s v) a b =
        boost3DAlg γ s v 0 a * boost3DAlg γ s v 0 b -
          ∑ k : Fin 3, boost3DAlg γ s v k.succ a * boost3DAlg γ s v k.succ b := by
    intro a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [hL]
    simp only [↓reduceIte, one_mul, Fin.succ_ne_zero, neg_mul, Finset.sum_neg_distrib]
    ring
  ext a b
  rw [heta a b]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_succ_zero]
    have hsum : (∑ k : Fin 3, (γ * s * v k) * (γ * s * v k)) =
        γ ^ 2 * s ^ 2 * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, hvsum, hγs]
    simp [minkowskiEta3D]
    ring
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_zero_succ,
      boost3DAlg_succ_zero, boost3DAlg_succ_succ]
    have hsplit :
        (∑ k : Fin 3, (γ * s * v k) * ((if k = j then 1 else 0) + (γ - 1) * v k * v j)) =
          (∑ k : Fin 3, (γ * s * v k) * (if k = j then (1 : ℝ) else 0)) +
            γ * (γ - 1) * s * v j * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit, sum_fin3_ite_right, hvsum]
    simp [minkowskiEta3D, (Fin.succ_ne_zero j).symm]
    ring
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_zero_succ,
      boost3DAlg_succ_zero, boost3DAlg_succ_succ]
    have hsplit :
        (∑ k : Fin 3, ((if k = i then 1 else 0) + (γ - 1) * v k * v i) * (γ * s * v k)) =
          (∑ k : Fin 3, (γ * s * v k) * (if k = i then (1 : ℝ) else 0)) +
            γ * (γ - 1) * s * v i * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit, sum_fin3_ite_right, hvsum]
    simp [minkowskiEta3D, Fin.succ_ne_zero]
    ring
  · simp_rw [boost3DAlg_zero_succ, boost3DAlg_succ_succ]
    have hsplit :
        (∑ k : Fin 3,
          ((if k = i then (1 : ℝ) else 0) + (γ - 1) * v k * v i) *
            ((if k = j then (1 : ℝ) else 0) + (γ - 1) * v k * v j)) =
          (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
            (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * ((γ - 1) * v k * v j)) +
            (∑ k : Fin 3, ((γ - 1) * v i * v k) * (if k = j then (1 : ℝ) else 0)) +
            (γ - 1) ^ 2 * v i * v j * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : (if k = i then (1 : ℝ) else 0) = if i = k then (1 : ℝ) else 0 := by
        simp [eq_comm]
      rw [heq]
      ring
    rw [hsplit, sum_fin3_ite_ite, sum_fin3_ite_left, sum_fin3_ite_right, hvsum]
    have hcoeff : γ * s * v i * (γ * s * v j) -
        ((γ - 1) * v i * v j + (γ - 1) * v i * v j + (γ - 1) ^ 2 * v i * v j * 1) = 0 := by
      calc γ * s * v i * (γ * s * v j) -
            ((γ - 1) * v i * v j + (γ - 1) * v i * v j + (γ - 1) ^ 2 * v i * v j * 1)
          = (γ ^ 2 * s ^ 2 - (γ ^ 2 - 1)) * v i * v j := by ring
        _ = 0 := by rw [hγs]; ring
    simp [minkowskiEta3D, Fin.succ_ne_zero]
    split_ifs <;> linarith

lemma boost3DAlg_mul_neg {γ s : ℝ} {v : Fin 3 → ℝ}
    (hγs : γ ^ 2 * s ^ 2 = γ ^ 2 - 1) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    boost3DAlg γ s v * boost3DAlg γ s (-v) = 1 := by
  have hvsum : (∑ k : Fin 3, v k ^ 2) = 1 := by
    simpa [Fin.sum_univ_three] using hv
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_zero_succ, boost3DAlg_succ_zero]
    have hsum : (∑ k : Fin 3, (γ * s * v k) * (γ * s * (-v) k)) =
        -(γ ^ 2 * s ^ 2 * ∑ k : Fin 3, v k ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.neg_apply]
      ring
    rw [hsum, hvsum, hγs]
    simp
    ring
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_zero_succ, boost3DAlg_succ_succ]
    have hsplit : (∑ k : Fin 3, (γ * s * v k) *
        ((if k = j then (1 : ℝ) else 0) + (γ - 1) * (-v) k * (-v) j)) =
        (∑ k : Fin 3, (γ * s * v k) * (if k = j then (1 : ℝ) else 0)) +
          γ * (γ - 1) * s * v j * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.neg_apply]
      ring
    rw [hsplit, sum_fin3_ite_right, hvsum]
    simp [Pi.neg_apply, (Fin.succ_ne_zero j).symm]
    ring
  · simp_rw [boost3DAlg_zero_zero, boost3DAlg_succ_zero, boost3DAlg_succ_succ]
    have hsplit : (∑ k : Fin 3,
        ((if i = k then (1 : ℝ) else 0) + (γ - 1) * v i * v k) * (γ * s * (-v) k)) =
        -(∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * (γ * s * v k)) -
          γ * (γ - 1) * s * v i * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.neg_apply]
      ring
    rw [hsplit, sum_fin3_ite_left, hvsum]
    simp [Fin.succ_ne_zero]
    ring
  · simp_rw [boost3DAlg_zero_succ, boost3DAlg_succ_zero, boost3DAlg_succ_succ]
    have hsplit : (∑ k : Fin 3,
        ((if i = k then (1 : ℝ) else 0) + (γ - 1) * v i * v k) *
          ((if k = j then (1 : ℝ) else 0) + (γ - 1) * (-v) k * (-v) j)) =
        (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
          (∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * ((γ - 1) * v k * v j)) +
          (∑ k : Fin 3, ((γ - 1) * v i * v k) * (if k = j then (1 : ℝ) else 0)) +
          (γ - 1) ^ 2 * v i * v j * ∑ k : Fin 3, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.neg_apply]
      ring
    rw [hsplit, sum_fin3_ite_ite, sum_fin3_ite_left, sum_fin3_ite_right, hvsum]
    have hcoeff : -(γ * s * v i * (γ * s * v j)) +
        ((γ - 1) * v i * v j + (γ - 1) * v i * v j + (γ - 1) ^ 2 * v i * v j) = 0 := by
      calc -(γ * s * v i * (γ * s * v j)) +
            ((γ - 1) * v i * v j + (γ - 1) * v i * v j + (γ - 1) ^ 2 * v i * v j)
          = (-(γ ^ 2 * s ^ 2 - (γ ^ 2 - 1))) * v i * v j := by ring
        _ = 0 := by rw [hγs]; ring
    simp [Matrix.one_apply]
    split_ifs <;> linarith

lemma boost3DAlg_det_poly (γ s : ℝ) (v : Fin 3 → ℝ) :
    (boost3DAlg γ s v).det =
      γ * (1 + (γ - 1 - γ * s ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  have h10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have h12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have h31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have h32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs0 : (0 : Fin 3).succ = 1 := by decide
  have hs1 : (1 : Fin 3).succ = 2 := by decide
  have hs2 : (2 : Fin 3).succ = 3 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, boost3DAlg,
    h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
  ring

lemma gamma_sq_sin_sq {κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    (1 / |Real.cos κ|) ^ 2 * Real.sin κ ^ 2 = (1 / |Real.cos κ|) ^ 2 - 1 := by
  have habs : |Real.cos κ| ≠ 0 := abs_ne_zero.mpr hcos
  field_simp [habs]
  rw [sq_abs]
  linarith [Real.sin_sq_add_cos_sq κ]

theorem lorentz3D_mulVec_rest {κ : ℝ} (hcos : Real.cos κ ≠ 0) (v : Fin 3 → ℝ) :
    (lorentz3D κ v).mulVec restFourVel3D = fourVel3D κ v := by
  have h1 : orientationCharge κ * |Real.cos κ|⁻¹ = (Real.cos κ)⁻¹ := by
    simpa [div_eq_mul_inv] using orientationCharge_div_abs_cos hcos
  have hcomp : ∀ x : ℝ,
      orientationCharge κ * (|Real.cos κ|⁻¹ * Real.sin κ * x) =
        Real.sin κ * x / Real.cos κ := by
    intro x
    calc orientationCharge κ * (|Real.cos κ|⁻¹ * Real.sin κ * x)
        = (orientationCharge κ * |Real.cos κ|⁻¹) * (Real.sin κ * x) := by ring
      _ = (Real.cos κ)⁻¹ * (Real.sin κ * x) := by rw [h1]
      _ = Real.sin κ * x / Real.cos κ := by ring
  ext i
  fin_cases i
  all_goals
    simp [lorentz3D, boost3D, boost3DAlg, restFourVel3D, fourVel3D,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, hcomp]

theorem lorentz3D_preserves_eta {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (lorentz3D κ v)ᵀ * minkowskiEta3D * lorentz3D κ v = minkowskiEta3D := by
  rw [lorentz3D, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← sq, orientationCharge_sq hcos, one_smul]
  exact boost3DAlg_preserves_eta (gamma_sq_sin_sq hcos) hv

theorem lorentz3D_det {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (lorentz3D κ v).det = 1 := by
  have hε4 : orientationCharge κ ^ 4 = 1 := by
    calc orientationCharge κ ^ 4
        = (orientationCharge κ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [orientationCharge_sq hcos]; norm_num
  have hγs := gamma_sq_sin_sq hcos
  rw [lorentz3D, Matrix.det_smul, Fintype.card_fin, hε4, one_mul, boost3D,
    boost3DAlg_det_poly, hv]
  linarith

theorem lorentz3D_mul_neg_dir {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    lorentz3D κ v * lorentz3D κ (-v) = 1 := by
  rw [lorentz3D, lorentz3D, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, orientationCharge_sq hcos, one_smul]
  exact boost3DAlg_mul_neg (gamma_sq_sin_sq hcos) hv

theorem lorentz3D_pi (v : Fin 3 → ℝ) :
    lorentz3D Real.pi v = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [lorentz3D, boost3D, boost3DAlg, orientationCharge_pi,
      Real.cos_pi, Real.sin_pi]

theorem so13_time_component_ge_one {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) :
    1 ≤ Λ 0 0 ∨ Λ 0 0 ≤ -1 := by
  have h00 := Matrix.ext_iff.mpr heta 0 0
  have heq : Λ 0 0 ^ 2 - (Λ 1 0 ^ 2 + Λ 2 0 ^ 2 + Λ 3 0 ^ 2) = 1 := by
    have h1 : (Λᵀ * minkowskiEta3D * Λ) 0 0 = 1 := by
      simpa [minkowskiEta3D] using h00
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiEta3D] at h1
    linarith
  have hsq : 1 ≤ Λ 0 0 ^ 2 := by
    nlinarith [sq_nonneg (Λ 1 0), sq_nonneg (Λ 2 0), sq_nonneg (Λ 3 0)]
  rcases le_or_gt 0 (Λ 0 0) with hpos | hneg
  · left
    nlinarith
  · right
    nlinarith

theorem neg_one_4D_comm_and_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    (-(1 : Matrix (Fin 4) (Fin 4) ℝ)) * Λ = Λ * (-(1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      (-(1 : Matrix (Fin 4) (Fin 4) ℝ)) * (-(1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
  constructor <;> simp

theorem spatialRot_preserves_eta {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    (spatialRot R)ᵀ * minkowskiEta3D * spatialRot R = minkowskiEta3D := by
  have h0s : ∀ k : Fin 3, (0 : Fin 4) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  have hL : ∀ a k : Fin 4,
      ((spatialRot R)ᵀ * minkowskiEta3D) a k =
        (if k = 0 then (1 : ℝ) else -1) * spatialRot R k a := by
    intro a k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [minkowskiEta3D, Matrix.transpose_apply, mul_comm]
    · intro x _ hxk
      simp [minkowskiEta3D, hxk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp_rw [hL]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [spatialRot_zero_zero, spatialRot_succ_zero, minkowskiEta3D]
  · simp [spatialRot_zero_zero, spatialRot_zero_succ, spatialRot_succ_zero, minkowskiEta3D, h0s]
  · simp [spatialRot_zero_succ, spatialRot_succ_zero, minkowskiEta3D, Fin.succ_ne_zero]
  · have hsum : (∑ x : Fin 3, R x i * R x j) = if i = j then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        Matrix.ext_iff.mpr hR i j
    simp only [spatialRot_zero_succ, spatialRot_succ_succ, Fin.succ_ne_zero, ↓reduceIte,
      mul_zero, zero_add, neg_mul, one_mul, Finset.sum_neg_distrib, hsum]
    simp [minkowskiEta3D, Fin.succ_ne_zero]
    split_ifs <;> ring

end

/-! ## 定理4.3(5) SO(1,3)極分解と直積構造 -/
@[expose] public section

theorem spatialRot_det (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (spatialRot R).det = R.det := by
  have h0 : spatialRot R 0 0 = 1 := rfl
  have h1 : spatialRot R 0 1 = 0 := rfl
  have h2 : spatialRot R 0 2 = 0 := rfl
  have h3 : spatialRot R 0 3 = 0 := rfl
  have hsub : (spatialRot R).submatrix Fin.succ (0 : Fin 4).succAbove = R := by
    ext i j
    simp [spatialRot_succ_succ]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h0, h1, h2, h3, hsub]
  simp

theorem so13_direct_product_decomp {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (hdet : Λ.det = 1) :
    ∃! p : ℝ × Matrix (Fin 4) (Fin 4) ℝ,
      (p.1 = 1 ∨ p.1 = -1) ∧
      (p.2ᵀ * minkowskiEta3D * p.2 = minkowskiEta3D ∧ p.2.det = 1 ∧ 1 ≤ p.2 0 0) ∧
      Λ = p.1 • p.2 := by
  rcases so13_time_component_ge_one heta with hpos | hneg
  · refine ⟨(1, Λ), ⟨Or.inl rfl, ⟨heta, hdet, hpos⟩, by simp⟩, ?_⟩
    rintro ⟨ε, B⟩ ⟨hε, ⟨_, _, hB0⟩, hΛ⟩
    rcases hε with rfl | rfl
    · have hB : B = Λ := by simpa using hΛ.symm
      simp [hB]
    · have h00 : Λ 0 0 = -B 0 0 := by
        simpa using Matrix.ext_iff.mpr hΛ 0 0
      linarith
  · have hneg_eta : (-Λ)ᵀ * minkowskiEta3D * (-Λ) = minkowskiEta3D := by
      simpa [Matrix.transpose_neg] using heta
    have hneg_det : (-Λ).det = 1 := by
      rw [Matrix.det_neg, Fintype.card_fin]
      norm_num [hdet]
    have hneg_00 : 1 ≤ (-Λ) 0 0 := by
      change 1 ≤ -Λ 0 0
      linarith
    refine ⟨(-1, -Λ), ⟨Or.inr rfl, ⟨hneg_eta, hneg_det, hneg_00⟩, by simp⟩, ?_⟩
    rintro ⟨ε, B⟩ ⟨hε, ⟨_, _, hB0⟩, hΛ⟩
    rcases hε with rfl | rfl
    · have h00 : Λ 0 0 = B 0 0 := by
        simpa using Matrix.ext_iff.mpr hΛ 0 0
      linarith
    · have hB : B = -Λ := by
        have h1 : Λ = -B := by simpa using hΛ
        rw [h1, neg_neg]
      simp [hB]

lemma boost3D_zero (v : Fin 3 → ℝ) :
    boost3D 0 v = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b
  all_goals simp [boost3D, boost3DAlg]

lemma so13_eq_spatialRot_of_col_zero {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Qᵀ * minkowskiEta3D * Q = minkowskiEta3D) (hdet : Q.det = 1)
    (h00 : Q 0 0 = 1) (hi0 : ∀ i : Fin 3, Q i.succ 0 = 0) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧ Q = spatialRot R := by
  have hL : ∀ a k : Fin 4,
      (Qᵀ * minkowskiEta3D) a k = (if k = 0 then (1 : ℝ) else -1) * Q k a := by
    intro a k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [minkowskiEta3D, Matrix.transpose_apply, mul_comm]
    · intro x _ hxk
      simp [minkowskiEta3D, hxk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hinner : ∀ a b : Fin 4,
      (Qᵀ * minkowskiEta3D * Q) a b =
        Q 0 a * Q 0 b - ∑ k : Fin 3, Q k.succ a * Q k.succ b := by
    intro a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp_rw [hL]
    simp only [↓reduceIte, one_mul, Fin.succ_ne_zero, neg_mul, Finset.sum_neg_distrib]
    ring
  have h0j : ∀ j : Fin 3, Q 0 j.succ = 0 := by
    intro j
    have h := Matrix.ext_iff.mpr heta 0 j.succ
    rw [hinner 0 j.succ] at h
    have hsum : (∑ k : Fin 3, Q k.succ 0 * Q k.succ j.succ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hi0 k, zero_mul]
    have hη : minkowskiEta3D 0 j.succ = 0 := by
      simp [minkowskiEta3D, (Fin.succ_ne_zero j).symm]
    rw [h00, hsum, hη] at h
    linarith
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Q i.succ j.succ
  have hQ : Q = spatialRot R := by
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · rw [h00, spatialRot_zero_zero]
    · rw [h0j j, spatialRot_zero_succ]
    · rw [hi0 i, spatialRot_succ_zero]
    · rw [spatialRot_succ_succ]
      rfl
  have hR : Rᵀ * R = 1 := by
    ext i j
    have h := Matrix.ext_iff.mpr heta i.succ j.succ
    rw [hinner i.succ j.succ, h0j i, h0j j] at h
    have hη : minkowskiEta3D i.succ j.succ = -(if i = j then (1 : ℝ) else 0) := by
      split_ifs with hij
      · subst hij
        simp [minkowskiEta3D, Fin.succ_ne_zero]
      · have h' : i.succ ≠ j.succ := fun hs => hij (Fin.succ_injective _ hs)
        simp [minkowskiEta3D, h']
    rw [hη] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, R, Matrix.of_apply]
    split_ifs at h ⊢ <;> linarith
  have hRdet : R.det = 1 := by
    rw [← spatialRot_det, ← hQ, hdet]
  exact ⟨R, hR, hRdet, hQ⟩

lemma so13_plus_polar_decomposition {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hBeta : Bᵀ * minkowskiEta3D * B = minkowskiEta3D) (hBdet : B.det = 1)
    (hB00 : 1 ≤ B 0 0) :
    ∃ κ₀ : ℝ, ∃ v : Fin 3 → ℝ, ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      0 ≤ κ₀ ∧ κ₀ ≤ Real.pi ∧
      0 < Real.cos κ₀ ∧ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      Rᵀ * R = 1 ∧ R.det = 1 ∧ B = boost3D κ₀ v * spatialRot R := by
  have hcol0 : B 0 0 ^ 2 - (B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2) = 1 := by
    have h00 := Matrix.ext_iff.mpr hBeta 0 0
    have h1 : (Bᵀ * minkowskiEta3D * B) 0 0 = 1 := by
      simpa [minkowskiEta3D] using h00
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiEta3D] at h1
    linarith
  rcases eq_or_lt_of_le hB00 with hB1 | hBgt
  · have hB00_eq : B 0 0 = 1 := hB1.symm
    have hsp0 : B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2 = 0 := by
      rw [hB00_eq] at hcol0
      linarith
    have hBi0 : ∀ i : Fin 3, B i.succ 0 = 0 := by
      intro i
      fin_cases i
      · change B 1 0 = 0
        nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 2 0), sq_nonneg (B 3 0)]
      · change B 2 0 = 0
        nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 2 0), sq_nonneg (B 3 0)]
      · change B 3 0 = 0
        nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 2 0), sq_nonneg (B 3 0)]
    obtain ⟨R, hR, hRdet, hBR⟩ := so13_eq_spatialRot_of_col_zero hBeta hBdet hB00_eq hBi0
    refine ⟨0, ![1, 0, 0], R, le_rfl, Real.pi_pos.le, by simp, by norm_num, hR, hRdet, ?_⟩
    rw [boost3D_zero, Matrix.one_mul, hBR]
  · set γ := B 0 0
    have hγ_pos : 0 < γ := by linarith
    have hγ2_pos : 0 < γ ^ 2 - 1 := by nlinarith
    set r := Real.sqrt (γ ^ 2 - 1)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hγ2_pos
    have hr_sq : r ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hγ2_pos.le
    set κ₀ := Real.arccos (1 / γ)
    have hinv_pos : 0 < 1 / γ := div_pos one_pos hγ_pos
    have hinv_le : 1 / γ ≤ 1 := (div_le_one hγ_pos).mpr hBgt.le
    have hcosκ₀ : Real.cos κ₀ = 1 / γ := Real.cos_arccos (by linarith) hinv_le
    have hcosκ₀_pos : 0 < Real.cos κ₀ := by
      rw [hcosκ₀]
      exact hinv_pos
    have habsκ₀ : 1 / |Real.cos κ₀| = γ := by
      rw [abs_of_pos hcosκ₀_pos, hcosκ₀, one_div_one_div]
    have hsinκ₀ : Real.sin κ₀ = r / γ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (1 / γ) ^ 2 = (r / γ) ^ 2 := by
        rw [div_pow, div_pow, one_pow, hr_sq]
        calc 1 - 1 / γ ^ 2
            = γ ^ 2 / γ ^ 2 - 1 / γ ^ 2 := by rw [div_self (pow_ne_zero 2 hγ_pos.ne')]
          _ = (γ ^ 2 - 1) / γ ^ 2 := by rw [sub_div]
      rw [h1, Real.sqrt_sq (div_pos hr_pos hγ_pos).le]
    let v : Fin 3 → ℝ := fun i => B i.succ 0 / r
    have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      change (B 1 0 / r) ^ 2 + (B 2 0 / r) ^ 2 + (B 3 0 / r) ^ 2 = 1
      have hsum_eq : B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2 = r ^ 2 := by linarith
      calc (B 1 0 / r) ^ 2 + (B 2 0 / r) ^ 2 + (B 3 0 / r) ^ 2
          = (B 1 0 ^ 2 + B 2 0 ^ 2 + B 3 0 ^ 2) / r ^ 2 := by
              rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
        _ = r ^ 2 / r ^ 2 := by rw [hsum_eq]
        _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
    have hnegv : (-v) 0 ^ 2 + (-v) 1 ^ 2 + (-v) 2 ^ 2 = 1 := by
      simp only [Pi.neg_apply, neg_sq]
      exact hv
    have hγs : γ ^ 2 * (r / γ) ^ 2 = γ ^ 2 - 1 := by
      rw [div_pow, hr_sq]
      exact mul_div_cancel₀ (γ ^ 2 - 1) (pow_ne_zero 2 hγ_pos.ne')
    have hboost_eq : boost3D κ₀ v = boost3DAlg γ (r / γ) v := by
      rw [boost3D, habsκ₀, hsinκ₀]
    have hboost_neg_eq : boost3D κ₀ (-v) = boost3DAlg γ (r / γ) (-v) := by
      rw [boost3D, habsκ₀, hsinκ₀]
    have hBcol : ∀ k : Fin 4, B k 0 = boost3DAlg γ (r / γ) v k 0 := by
      refine Fin.cases ?_ (fun i => ?_)
      · rfl
      · rw [boost3DAlg_succ_zero]
        change B i.succ 0 = γ * (r / γ) * (B i.succ 0 / r)
        rw [mul_div_cancel₀ r hγ_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
    set Q := boost3D κ₀ (-v) * B
    have hbn_eta : (boost3D κ₀ (-v))ᵀ * minkowskiEta3D * boost3D κ₀ (-v) = minkowskiEta3D := by
      rw [hboost_neg_eq]
      exact boost3DAlg_preserves_eta hγs hnegv
    have hQeta : Qᵀ * minkowskiEta3D * Q = minkowskiEta3D := by
      calc Qᵀ * minkowskiEta3D * Q
          = Bᵀ * ((boost3D κ₀ (-v))ᵀ * minkowskiEta3D * boost3D κ₀ (-v)) * B := by
              simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Bᵀ * minkowskiEta3D * B := by rw [hbn_eta]
        _ = minkowskiEta3D := hBeta
    have hbn_det : (boost3D κ₀ (-v)).det = 1 := by
      rw [hboost_neg_eq, boost3DAlg_det_poly, hnegv]
      calc γ * (1 + (γ - 1 - γ * (r / γ) ^ 2) * 1)
          = γ ^ 2 - γ ^ 2 * (r / γ) ^ 2 := by ring
        _ = γ ^ 2 - (γ ^ 2 - 1) := by rw [hγs]
        _ = 1 := by ring
    have hQdet : Q.det = 1 := by
      rw [Matrix.det_mul, hbn_det, hBdet, one_mul]
    have hmul_inv : boost3DAlg γ (r / γ) (-v) * boost3DAlg γ (r / γ) v = 1 := by
      simpa [neg_neg] using boost3DAlg_mul_neg hγs hnegv
    have hQcol : ∀ a : Fin 4, Q a 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) a 0 := by
      intro a
      calc Q a 0
          = ∑ k : Fin 4, boost3DAlg γ (r / γ) (-v) a k * B k 0 := by
              simp only [Q, hboost_neg_eq, Matrix.mul_apply]
        _ = ∑ k : Fin 4, boost3DAlg γ (r / γ) (-v) a k * boost3DAlg γ (r / γ) v k 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hBcol k]
        _ = (boost3DAlg γ (r / γ) (-v) * boost3DAlg γ (r / γ) v) a 0 := by
              rw [Matrix.mul_apply]
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) a 0 := by rw [hmul_inv]
    have hQ00 : Q 0 0 = 1 := by
      simpa using hQcol 0
    have hQi0 : ∀ i : Fin 3, Q i.succ 0 = 0 := by
      intro i
      simpa [Matrix.one_apply, Fin.succ_ne_zero] using hQcol i.succ
    obtain ⟨R, hR, hRdet, hQR⟩ := so13_eq_spatialRot_of_col_zero hQeta hQdet hQ00 hQi0
    have hmul_id : boost3D κ₀ v * boost3D κ₀ (-v) = 1 := by
      rw [hboost_eq, hboost_neg_eq]
      exact boost3DAlg_mul_neg hγs hv
    have hB_eq : B = boost3D κ₀ v * spatialRot R := by
      calc B = 1 * B := by rw [Matrix.one_mul]
        _ = (boost3D κ₀ v * boost3D κ₀ (-v)) * B := by rw [hmul_id]
        _ = boost3D κ₀ v * Q := by rw [Matrix.mul_assoc]
        _ = boost3D κ₀ v * spatialRot R := by rw [hQR]
    exact ⟨κ₀, v, R, Real.arccos_nonneg _, Real.arccos_le_pi _,
      hcosκ₀_pos, hv, hR, hRdet, hB_eq⟩

theorem so13_polar_decomposition {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (hdet : Λ.det = 1) :
    ∃ κ : ℝ, ∃ v : Fin 3 → ℝ, ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      0 ≤ κ ∧ κ ≤ Real.pi ∧ Real.cos κ ≠ 0 ∧ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      Rᵀ * R = 1 ∧ R.det = 1 ∧ Λ = lorentz3D κ v * spatialRot R := by
  obtain ⟨⟨ε, B⟩, ⟨hε, ⟨hBeta, hBdet, hB00⟩, hΛ⟩, _⟩ := so13_direct_product_decomp heta hdet
  obtain ⟨κ₀, v, R, hκ₀_ge, hκ₀_le, hcosκ₀_pos, hv, hR, hRdet, hB_eq⟩ :=
    so13_plus_polar_decomposition hBeta hBdet hB00
  rcases hε with rfl | rfl
  · refine ⟨κ₀, v, R, hκ₀_ge, hκ₀_le, hcosκ₀_pos.ne', hv, hR, hRdet, ?_⟩
    rw [hΛ, one_smul, hB_eq, lorentz3D, orientationCharge_of_pos hcosκ₀_pos, one_smul]
  · have hcos_pi : Real.cos (Real.pi - κ₀) < 0 := by
      rw [Real.cos_pi_sub]
      linarith
    have hboost_pi : boost3D (Real.pi - κ₀) v = boost3D κ₀ v := by
      simp only [boost3D, Real.cos_pi_sub, abs_neg, Real.sin_pi_sub]
    refine ⟨Real.pi - κ₀, v, R, by linarith, by linarith, hcos_pi.ne, hv, hR, hRdet, ?_⟩
    rw [hΛ, hB_eq, lorentz3D, orientationCharge_of_neg hcos_pi, hboost_pi, Matrix.smul_mul]

theorem so13_polar_decomposition_unique
    {κ₁ κ₂ : ℝ} {v₁ v₂ : Fin 3 → ℝ} {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hcos₁ : Real.cos κ₁ ≠ 0) (hcos₂ : Real.cos κ₂ ≠ 0)
    (hv₁ : v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2 = 1)
    (hΛ : lorentz3D κ₁ v₁ * spatialRot R₁ = lorentz3D κ₂ v₂ * spatialRot R₂) :
    lorentz3D κ₁ v₁ = lorentz3D κ₂ v₂ ∧ R₁ = R₂ := by
  have hcol : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 4),
      (M * spatialRot R) a 0 = M a 0 := by
    intro M R a
    rw [Matrix.mul_apply, Fin.sum_univ_succ, spatialRot_zero_zero, mul_one]
    have hzero : (∑ k : Fin 3, M a k.succ * spatialRot R k.succ 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [spatialRot_succ_zero, mul_zero]
    rw [hzero, add_zero]
  have hLcol : ∀ a : Fin 4, lorentz3D κ₁ v₁ a 0 = lorentz3D κ₂ v₂ a 0 := by
    intro a
    have h := Matrix.ext_iff.mpr hΛ a 0
    rwa [hcol, hcol] at h
  have hcol_eq : ∀ {κ : ℝ} (hcos : Real.cos κ ≠ 0) (v : Fin 3 → ℝ) (a : Fin 4),
      lorentz3D κ v a 0 = fourVel3D κ v a := by
    intro κ hcos v a
    have h := congr_fun (lorentz3D_mulVec_rest hcos v) a
    simpa [restFourVel3D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
  have hcos_eq : Real.cos κ₁ = Real.cos κ₂ := by
    have h0 := hLcol 0
    rw [hcol_eq hcos₁ v₁ 0, hcol_eq hcos₂ v₂ 0] at h0
    have h0' : 1 / Real.cos κ₁ = 1 / Real.cos κ₂ := by
      simpa [fourVel3D] using h0
    calc Real.cos κ₁
        = Real.cos κ₁ * (1 / Real.cos κ₂ * Real.cos κ₂) := by
            rw [div_mul_cancel₀ _ hcos₂, mul_one]
      _ = Real.cos κ₁ * (1 / Real.cos κ₁ * Real.cos κ₂) := by rw [← h0']
      _ = (1 / Real.cos κ₁ * Real.cos κ₁) * Real.cos κ₂ := by ring
      _ = Real.cos κ₂ := by rw [div_mul_cancel₀ _ hcos₁, one_mul]
  have hε_eq : orientationCharge κ₁ = orientationCharge κ₂ := by
    simp [orientationCharge, hcos_eq]
  have hsv : ∀ i : Fin 3, Real.sin κ₁ * v₁ i = Real.sin κ₂ * v₂ i := by
    intro i
    have hi := hLcol i.succ
    rw [hcol_eq hcos₁ v₁ i.succ, hcol_eq hcos₂ v₂ i.succ] at hi
    have hdiv : Real.sin κ₁ * v₁ i / Real.cos κ₁ = Real.sin κ₂ * v₂ i / Real.cos κ₂ := by
      fin_cases i <;> simpa [fourVel3D] using hi
    rw [← hcos_eq] at hdiv
    calc Real.sin κ₁ * v₁ i
        = Real.sin κ₁ * v₁ i / Real.cos κ₁ * Real.cos κ₁ :=
            (div_mul_cancel₀ _ hcos₁).symm
      _ = Real.sin κ₂ * v₂ i / Real.cos κ₁ * Real.cos κ₁ := by rw [hdiv]
      _ = Real.sin κ₂ * v₂ i := div_mul_cancel₀ _ hcos₁
  have hboost : boost3D κ₁ v₁ = boost3D κ₂ v₂ := by
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [boost3D, boost3DAlg_zero_zero, hcos_eq]
    · simp only [boost3D, boost3DAlg_zero_succ, hcos_eq]
      calc 1 / |Real.cos κ₂| * Real.sin κ₁ * v₁ j
          = 1 / |Real.cos κ₂| * (Real.sin κ₁ * v₁ j) := by ring
        _ = 1 / |Real.cos κ₂| * (Real.sin κ₂ * v₂ j) := by rw [hsv j]
        _ = 1 / |Real.cos κ₂| * Real.sin κ₂ * v₂ j := by ring
    · simp only [boost3D, boost3DAlg_succ_zero, hcos_eq]
      calc 1 / |Real.cos κ₂| * Real.sin κ₁ * v₁ i
          = 1 / |Real.cos κ₂| * (Real.sin κ₁ * v₁ i) := by ring
        _ = 1 / |Real.cos κ₂| * (Real.sin κ₂ * v₂ i) := by rw [hsv i]
        _ = 1 / |Real.cos κ₂| * Real.sin κ₂ * v₂ i := by ring
    · simp only [boost3D, boost3DAlg_succ_succ, hcos_eq]
      by_cases hsin : Real.sin κ₁ = 0
      · have habs1 : |Real.cos κ₁| = 1 := by
          have hsq : |Real.cos κ₁| ^ 2 = 1 := by
            rw [sq_abs]
            have hsc := Real.sin_sq_add_cos_sq κ₁
            rw [hsin] at hsc
            linarith
          nlinarith [abs_nonneg (Real.cos κ₁)]
        rw [← hcos_eq, habs1]
        ring
      · have hsin_sq : Real.sin κ₂ ^ 2 = Real.sin κ₁ ^ 2 := by
          have h1 := Real.sin_sq_add_cos_sq κ₁
          have h2 := Real.sin_sq_add_cos_sq κ₂
          rw [hcos_eq] at h1
          linarith
        have hvv : v₁ i * v₁ j = v₂ i * v₂ j := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hsin)
          calc Real.sin κ₁ ^ 2 * (v₁ i * v₁ j)
              = (Real.sin κ₁ * v₁ i) * (Real.sin κ₁ * v₁ j) := by ring
            _ = (Real.sin κ₂ * v₂ i) * (Real.sin κ₂ * v₂ j) := by rw [hsv i, hsv j]
            _ = Real.sin κ₂ ^ 2 * (v₂ i * v₂ j) := by ring
            _ = Real.sin κ₁ ^ 2 * (v₂ i * v₂ j) := by rw [hsin_sq]
        congr 1
        calc (1 / |Real.cos κ₂| - 1) * v₁ i * v₁ j
            = (1 / |Real.cos κ₂| - 1) * (v₁ i * v₁ j) := by ring
          _ = (1 / |Real.cos κ₂| - 1) * (v₂ i * v₂ j) := by rw [hvv]
          _ = (1 / |Real.cos κ₂| - 1) * v₂ i * v₂ j := by ring
  have hL_eq : lorentz3D κ₁ v₁ = lorentz3D κ₂ v₂ := by
    rw [lorentz3D, lorentz3D, hε_eq, hboost]
  have hnegv₁ : (-v₁) 0 ^ 2 + (-v₁) 1 ^ 2 + (-v₁) 2 ^ 2 = 1 := by
    simp only [Pi.neg_apply, neg_sq]
    exact hv₁
  have hinv : lorentz3D κ₁ (-v₁) * lorentz3D κ₁ v₁ = 1 := by
    simpa [neg_neg] using lorentz3D_mul_neg_dir hcos₁ hnegv₁
  have hrot : spatialRot R₁ = spatialRot R₂ := by
    calc spatialRot R₁
        = 1 * spatialRot R₁ := (Matrix.one_mul _).symm
      _ = (lorentz3D κ₁ (-v₁) * lorentz3D κ₁ v₁) * spatialRot R₁ := by rw [hinv]
      _ = lorentz3D κ₁ (-v₁) * (lorentz3D κ₁ v₁ * spatialRot R₁) := by rw [Matrix.mul_assoc]
      _ = lorentz3D κ₁ (-v₁) * (lorentz3D κ₂ v₂ * spatialRot R₂) := by rw [hΛ]
      _ = lorentz3D κ₁ (-v₁) * (lorentz3D κ₁ v₁ * spatialRot R₂) := by rw [hL_eq]
      _ = (lorentz3D κ₁ (-v₁) * lorentz3D κ₁ v₁) * spatialRot R₂ := by rw [← Matrix.mul_assoc]
      _ = 1 * spatialRot R₂ := by rw [hinv]
      _ = spatialRot R₂ := Matrix.one_mul _
  have hR_eq : R₁ = R₂ := by
    ext i j
    have hij := Matrix.ext_iff.mpr hrot i.succ j.succ
    simpa [spatialRot_succ_succ] using hij
  exact ⟨hL_eq, hR_eq⟩

end

/-! ## 命題4.4 時間膨張・Lorentz 収縮 (1+1)次元 -/
@[expose] public section

theorem time_dilation_1D {κ Δt Δx Δt' Δx' : ℝ}
    (hcoord : ![Δt, Δx] = (lorentz1D κ).mulVec ![Δt', Δx'])
    (hrest : Δx' = 0) :
    |Δt| = |Δt'| / |Real.cos κ| := by
  have ht : Δt = Δt' / Real.cos κ := by
    have h0 : Δt = (1 / Real.cos κ) * Δt' := by
      simpa [lorentz1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrest] using
        congr_fun hcoord 0
    rw [h0]
    ring
  rw [ht, abs_div]

theorem lorentz_contraction_1D {κ Δt Δx Δt' Δx' : ℝ} (hcos : Real.cos κ ≠ 0)
    (hcoord : ![Δt', Δx'] = (lorentz1D (-κ)).mulVec ![Δt, Δx])
    (hsim : Δt = 0) :
    |Δx| = |Real.cos κ| * |Δx'| := by
  have hx : Δx' = Δx / Real.cos κ := by
    have h1 : Δx' = (1 / Real.cos κ) * Δx := by
      simpa [lorentz1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsim,
        Real.cos_neg, Real.sin_neg] using congr_fun hcoord 1
    rw [h1]
    ring
  have hdx : Δx = Real.cos κ * Δx' := by
    rw [hx]
    field_simp [hcos]
  rw [hdx, abs_mul]

end

/-! ## 命題4.4 時間膨張・Lorentz 収縮 (1+3)次元 -/
@[expose] public section

lemma lorentz3D_spatial_of_simultaneous {κ : ℝ} {v : Fin 3 → ℝ} {Δx Δx' : Fin 4 → ℝ}
    (hcoord : Δx' = (lorentz3D κ (-v)).mulVec Δx) (hsim : Δx 0 = 0) (j : Fin 3) :
    Δx' j.succ = orientationCharge κ *
      (Δx j.succ + (1 / |Real.cos κ| - 1) * v j *
        (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3)) := by
  have hj := congr_fun hcoord j.succ
  rw [hj, lorentz3D, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hsim, mul_zero, zero_add]
  simp only [boost3D, boost3DAlg_succ_succ, Pi.neg_apply]
  fin_cases j
  all_goals
    simp [Fin.sum_univ_three]
    ring

theorem time_dilation_3D {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    {Δx Δx' : Fin 4 → ℝ}
    (hcoord : Δx = (lorentz3D κ v).mulVec Δx')
    (hrest : ∀ i : Fin 3, Δx' i.succ = 0) :
    |Δx 0| = |Δx' 0| / |Real.cos κ| := by
  have ht : Δx 0 = Δx' 0 / Real.cos κ := by
    have h0 : Δx 0 = (lorentz3D κ v).mulVec Δx' 0 := congr_fun hcoord 0
    rw [h0, lorentz3D, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hsp : (∑ i : Fin 3, boost3D κ v 0 i.succ * Δx' i.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hrest i, mul_zero]
    rw [hsp, add_zero, boost3D, boost3DAlg_zero_zero]
    have hε := orientationCharge_div_abs_cos hcos
    calc orientationCharge κ * (1 / |Real.cos κ| * Δx' 0)
        = (orientationCharge κ / |Real.cos κ|) * Δx' 0 := by ring
      _ = (1 / Real.cos κ) * Δx' 0 := by rw [hε]
      _ = Δx' 0 / Real.cos κ := by ring
  rw [ht, abs_div]

theorem lorentz_contraction_3D_parallel {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) {Δx Δx' : Fin 4 → ℝ}
    (hcoord : Δx' = (lorentz3D κ (-v)).mulVec Δx) (hsim : Δx 0 = 0) :
    |v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3| =
      |Real.cos κ| * |v 0 * Δx' 1 + v 1 * Δx' 2 + v 2 * Δx' 3| := by
  have h1 : Δx' 1 = orientationCharge κ *
      (Δx 1 + (1 / |Real.cos κ| - 1) * v 0 * (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3)) :=
    lorentz3D_spatial_of_simultaneous hcoord hsim 0
  have h2 : Δx' 2 = orientationCharge κ *
      (Δx 2 + (1 / |Real.cos κ| - 1) * v 1 * (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3)) :=
    lorentz3D_spatial_of_simultaneous hcoord hsim 1
  have h3 : Δx' 3 = orientationCharge κ *
      (Δx 3 + (1 / |Real.cos κ| - 1) * v 2 * (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3)) :=
    lorentz3D_spatial_of_simultaneous hcoord hsim 2
  have hpar : v 0 * Δx' 1 + v 1 * Δx' 2 + v 2 * Δx' 3 =
      (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3) / Real.cos κ := by
    have hε := orientationCharge_div_abs_cos hcos
    calc v 0 * Δx' 1 + v 1 * Δx' 2 + v 2 * Δx' 3
        = orientationCharge κ *
            (1 + (1 / |Real.cos κ| - 1) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
            (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3) := by
              rw [h1, h2, h3]
              ring
      _ = (orientationCharge κ / |Real.cos κ|) *
            (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3) := by
              rw [hv]
              ring
      _ = (1 / Real.cos κ) * (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3) := by rw [hε]
      _ = (v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3) / Real.cos κ := by ring
  have hdx : v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3 =
      Real.cos κ * (v 0 * Δx' 1 + v 1 * Δx' 2 + v 2 * Δx' 3) := by
    rw [hpar]
    field_simp [hcos]
  rw [hdx, abs_mul]

theorem lorentz_transverse_3D {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    {Δx Δx' : Fin 4 → ℝ}
    (hcoord : Δx' = (lorentz3D κ (-v)).mulVec Δx) (hsim : Δx 0 = 0)
    (hperp : v 0 * Δx 1 + v 1 * Δx 2 + v 2 * Δx 3 = 0) :
    (∀ j : Fin 3, Δx' j.succ = orientationCharge κ * Δx j.succ) ∧
      Δx' 1 ^ 2 + Δx' 2 ^ 2 + Δx' 3 ^ 2 = Δx 1 ^ 2 + Δx 2 ^ 2 + Δx 3 ^ 2 := by
  have hcomp : ∀ j : Fin 3, Δx' j.succ = orientationCharge κ * Δx j.succ := by
    intro j
    rw [lorentz3D_spatial_of_simultaneous hcoord hsim j, hperp]
    ring
  have h1 : Δx' 1 = orientationCharge κ * Δx 1 := hcomp 0
  have h2 : Δx' 2 = orientationCharge κ * Δx 2 := hcomp 1
  have h3 : Δx' 3 = orientationCharge κ * Δx 3 := hcomp 2
  refine ⟨hcomp, ?_⟩
  calc Δx' 1 ^ 2 + Δx' 2 ^ 2 + Δx' 3 ^ 2
      = orientationCharge κ ^ 2 * (Δx 1 ^ 2 + Δx 2 ^ 2 + Δx 3 ^ 2) := by
          rw [h1, h2, h3]
          ring
    _ = Δx 1 ^ 2 + Δx 2 ^ 2 + Δx 3 ^ 2 := by
          rw [orientationCharge_sq hcos]
          ring

end

/-! ## 定理5.2 Gudermann 変換と双曲線ブースト -/
@[expose] public section

noncomputable def gd (ζ : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp ζ) - Real.pi / 2

noncomputable def kappaOfRapidity (ε ζ : ℝ) : ℝ :=
  if 0 < ε then gd ζ else Real.pi - gd ζ

noncomputable def hyperbolicBoost (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh ζ, Real.sinh ζ;
      Real.sinh ζ, Real.cosh ζ]

theorem cos_gd (ζ : ℝ) : Real.cos (gd ζ) = 1 / Real.cosh ζ := by
  have hexp : 0 < Real.exp ζ := Real.exp_pos ζ
  have hden : 0 < 1 + Real.exp ζ ^ 2 := by positivity
  have hcosh : 0 < Real.cosh ζ := Real.cosh_pos ζ
  have hsq : Real.sqrt (1 + Real.exp ζ ^ 2) * Real.sqrt (1 + Real.exp ζ ^ 2) =
      1 + Real.exp ζ ^ 2 := Real.mul_self_sqrt hden.le
  rw [gd, Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 2 * (Real.exp ζ / Real.sqrt (1 + Real.exp ζ ^ 2)) *
      (1 / Real.sqrt (1 + Real.exp ζ ^ 2)) = 2 * Real.exp ζ / (1 + Real.exp ζ ^ 2) := by
    calc 2 * (Real.exp ζ / Real.sqrt (1 + Real.exp ζ ^ 2)) *
          (1 / Real.sqrt (1 + Real.exp ζ ^ 2))
        = 2 * Real.exp ζ / (Real.sqrt (1 + Real.exp ζ ^ 2) *
          Real.sqrt (1 + Real.exp ζ ^ 2)) := by ring
      _ = 2 * Real.exp ζ / (1 + Real.exp ζ ^ 2) := by rw [hsq]
  rw [h1, Real.cosh_eq, Real.exp_neg]
  field_simp [hexp.ne', hden.ne', hcosh.ne']
  ring

theorem sin_gd (ζ : ℝ) : Real.sin (gd ζ) = Real.tanh ζ := by
  have hexp : 0 < Real.exp ζ := Real.exp_pos ζ
  have hden : 0 < 1 + Real.exp ζ ^ 2 := by positivity
  have hcosh : 0 < Real.cosh ζ := Real.cosh_pos ζ
  have hsq : Real.sqrt (1 + Real.exp ζ ^ 2) ^ 2 = 1 + Real.exp ζ ^ 2 :=
    Real.sq_sqrt hden.le
  rw [gd, Real.sin_sub_pi_div_two, Real.cos_two_mul, Real.cos_arctan]
  have h1 : -(2 * (1 / Real.sqrt (1 + Real.exp ζ ^ 2)) ^ 2 - 1) =
      (Real.exp ζ ^ 2 - 1) / (1 + Real.exp ζ ^ 2) := by
    rw [div_pow, one_pow, hsq]
    field_simp [hden.ne']
    ring
  rw [h1, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [hexp.ne', hden.ne', hcosh.ne']
  ring

theorem cos_kappaOfRapidity {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ζ : ℝ) :
    Real.cos (kappaOfRapidity ε ζ) = ε / Real.cosh ζ := by
  rcases hε with rfl | rfl
  · simp [kappaOfRapidity, cos_gd]
  · have hnot : ¬ (0 : ℝ) < -1 := by norm_num
    simp [kappaOfRapidity, hnot, Real.cos_pi_sub, cos_gd, neg_div]

theorem sin_kappaOfRapidity (ε ζ : ℝ) :
    Real.sin (kappaOfRapidity ε ζ) = Real.tanh ζ := by
  unfold kappaOfRapidity
  split_ifs
  · exact sin_gd ζ
  · rw [Real.sin_pi_sub, sin_gd]

theorem hasDerivAt_gd (ζ : ℝ) : HasDerivAt gd (Real.cos (gd ζ)) ζ := by
  have hexp : 0 < Real.exp ζ := Real.exp_pos ζ
  have hden : 0 < 1 + Real.exp ζ ^ 2 := by positivity
  have hcosh : 0 < Real.cosh ζ := Real.cosh_pos ζ
  have h0 :=
    (((Real.hasDerivAt_arctan (Real.exp ζ)).comp ζ (Real.hasDerivAt_exp ζ)).const_mul 2).sub_const
      (Real.pi / 2)
  refine h0.congr_deriv ?_
  rw [cos_gd, Real.cosh_eq, Real.exp_neg]
  field_simp [hexp.ne', hden.ne', hcosh.ne']
  ring

theorem hasDerivAt_kappaOfRapidity {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ζ : ℝ) :
    HasDerivAt (kappaOfRapidity ε) (Real.cos (kappaOfRapidity ε ζ)) ζ := by
  rcases hε with rfl | rfl
  · have hfun : kappaOfRapidity 1 = gd := by
      ext x
      simp [kappaOfRapidity]
    rw [hfun]
    exact hasDerivAt_gd ζ
  · have hnot : ¬ (0 : ℝ) < -1 := by norm_num
    have hfun : kappaOfRapidity (-1) = fun x => Real.pi - gd x := by
      ext x
      simp [kappaOfRapidity, hnot]
    rw [hfun]
    have hsub := (hasDerivAt_const ζ Real.pi).sub (hasDerivAt_gd ζ)
    refine hsub.congr_deriv ?_
    rw [Real.cos_pi_sub]
    ring

theorem lorentz1D_eq_hyperbolicBoost {κ ζ : ℝ} (hκ : Real.cos κ ≠ 0)
    (hcos : Real.cos κ = orientationCharge κ / Real.cosh ζ)
    (hsin : Real.sin κ = Real.tanh ζ) :
    lorentz1D κ = orientationCharge κ • hyperbolicBoost ζ := by
  have hcosh : Real.cosh ζ ≠ 0 := (Real.cosh_pos ζ).ne'
  have hεsq : orientationCharge κ ^ 2 = 1 := orientationCharge_sq hκ
  have hε : orientationCharge κ ≠ 0 := by
    intro h0
    rw [h0] at hεsq
    norm_num at hεsq
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [lorentz1D, hyperbolicBoost, hcos, hsin, Real.tanh_eq_sinh_div_cosh]
  all_goals field_simp [hε, hcosh]
  all_goals rw [hεsq]
  all_goals ring

theorem hyperbolicBoost_mul (ζ₁ ζ₂ : ℝ) :
    hyperbolicBoost ζ₂ * hyperbolicBoost ζ₁ = hyperbolicBoost (ζ₁ + ζ₂) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [hyperbolicBoost, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add]
    ring

end

/-! ## 定理5.3 等固有加速度運動と光速障壁 -/
@[expose] public section

noncomputable def antiAccFourVel (a s : ℝ) : Fin 2 → ℝ :=
  ![-Real.cosh (a * s), Real.sinh (a * s)]

theorem hasDerivAt_kappaOfRapidity_proper_acc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a s : ℝ) :
    HasDerivAt (fun τ => kappaOfRapidity ε (ε * a * τ))
      (ε * a * Real.cos (kappaOfRapidity ε (ε * a * s))) s := by
  have hlin : HasDerivAt (fun τ => ε * a * τ) (ε * a) s := by
    simpa using (hasDerivAt_id s).const_mul (ε * a)
  have hcomp := (hasDerivAt_kappaOfRapidity hε (ε * a * s)).comp s hlin
  exact hcomp.congr_deriv (by ring)

theorem abs_tanh_lt_one (ζ : ℝ) : |Real.tanh ζ| < 1 := by
  have hcosh : 0 < Real.cosh ζ := Real.cosh_pos ζ
  have hsq : Real.sinh ζ ^ 2 < Real.cosh ζ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq ζ]
  have habs : |Real.sinh ζ| < Real.cosh ζ := by
    rw [← abs_of_pos hcosh]
    exact sq_lt_sq.mp hsq
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh]
  exact (div_lt_one hcosh).mpr habs

theorem antiAccFourVel_eq_boost (a s : ℝ) :
    antiAccFourVel a s = (hyperbolicBoost (-a * s)).mulVec (-restFourVel1D) := by
  ext i
  fin_cases i
  all_goals
    simp [antiAccFourVel, hyperbolicBoost, restFourVel1D, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, neg_mul, Real.cosh_neg, Real.sinh_neg]

theorem antiAccFourVel_velocity (a s : ℝ) :
    antiAccFourVel a s 1 / antiAccFourVel a s 0 = Real.tanh (-a * s) := by
  change Real.sinh (a * s) / (-Real.cosh (a * s)) = Real.tanh (-a * s)
  rw [Real.tanh_eq_sinh_div_cosh, neg_mul, Real.sinh_neg, Real.cosh_neg]
  ring

theorem antiAccFourVel_norm (a s : ℝ) :
    minkowskiInner1D (antiAccFourVel a s) (antiAccFourVel a s) = 1 := by
  simp [minkowskiInner1D, antiAccFourVel]
  linarith [Real.cosh_sq_sub_sinh_sq (a * s)]

theorem antiAcc_hyperbola {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    ((1 / a) * (Real.cosh (a * s) - 1) + 1 / a) ^ 2 -
      (-(1 / a) * Real.sinh (a * s)) ^ 2 = (1 / a) ^ 2 := by
  field_simp [ha]
  linarith [Real.cosh_sq_sub_sinh_sq (a * s)]

end

/-! ## 定義6.1 (1+3)次元平坦内積と時間的ベクトルの補助補題 -/
@[expose] public section

def metricInner (g : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν * u μ * v ν

lemma lagrange_identity_3D (v₁ v₂ v₃ u₁ u₂ u₃ : ℝ) :
    (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) -
      (v₁ * u₁ + v₂ * u₂ + v₃ * u₃) ^ 2 =
      (v₁ * u₂ - v₂ * u₁) ^ 2 + (v₂ * u₃ - v₃ * u₂) ^ 2 + (v₃ * u₁ - v₁ * u₃) ^ 2 := by
  ring

lemma metricInner_minkowski3D_eq (u v : Fin 4 → ℝ) :
    metricInner minkowskiEta3D u v =
      u 0 * v 0 - (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  simp [metricInner, minkowskiEta3D, Fin.sum_univ_four]
  ring

lemma metricInner_pullback (P : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    metricInner (Pᵀ * minkowskiEta3D * P) u v =
      metricInner minkowskiEta3D (P.mulVec u) (P.mulVec v) := by
  calc metricInner (Pᵀ * minkowskiEta3D * P) u v
      = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
            simp only [metricInner, Matrix.mul_apply, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            calc (∑ β : Fin 4,
                    (∑ α : Fin 4, P α μ * minkowskiEta3D α β) * P β ν * u μ * v ν)
                = ∑ β : Fin 4, ∑ α : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
                      refine Finset.sum_congr rfl fun β _ => ?_
                      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun α _ => by ring
              _ = ∑ α : Fin 4, ∑ β : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
            calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν))
                = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
                      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
              _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := Finset.sum_comm
              _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
                      refine Finset.sum_congr rfl fun α _ =>
                        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
              _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                    minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν) := by
                      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = metricInner minkowskiEta3D (P.mulVec u) (P.mulVec v) := by
          simp only [metricInner, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          calc (∑ μ : Fin 4, ∑ ν : Fin 4,
                  minkowskiEta3D α β * (P α μ * u μ) * (P β ν * v ν))
              = ∑ μ : Fin 4,
                  minkowskiEta3D α β * (P α μ * u μ) * (∑ ν : Fin 4, P β ν * v ν) := by
                    refine Finset.sum_congr rfl fun μ _ => ?_
                    rw [← Finset.mul_sum]
            _ = (∑ μ : Fin 4, minkowskiEta3D α β * (P α μ * u μ)) *
                  (∑ ν : Fin 4, P β ν * v ν) := by
                    rw [← Finset.sum_mul]
            _ = minkowskiEta3D α β * (∑ μ : Fin 4, P α μ * u μ) *
                  (∑ ν : Fin 4, P β ν * v ν) := by
                    congr 1
                    rw [← Finset.mul_sum]

theorem future_timelike_inner_pos {V₁ V₂ : Fin 4 → ℝ}
    (h1_tl : 0 < metricInner minkowskiEta3D V₁ V₁) (h1_fut : 0 < V₁ 0)
    (h2_tl : 0 < metricInner minkowskiEta3D V₂ V₂) (h2_fut : 0 < V₂ 0) :
    0 < metricInner minkowskiEta3D V₁ V₂ := by
  rw [metricInner_minkowski3D_eq] at h1_tl h2_tl ⊢
  have hcs : (V₁ 1 * V₂ 1 + V₁ 2 * V₂ 2 + V₁ 3 * V₂ 3) ^ 2 ≤
      (V₁ 1 ^ 2 + V₁ 2 ^ 2 + V₁ 3 ^ 2) * (V₂ 1 ^ 2 + V₂ 2 ^ 2 + V₂ 3 ^ 2) := by
    have hid := lagrange_identity_3D (V₁ 1) (V₁ 2) (V₁ 3) (V₂ 1) (V₂ 2) (V₂ 3)
    nlinarith [sq_nonneg (V₁ 1 * V₂ 2 - V₁ 2 * V₂ 1),
      sq_nonneg (V₁ 2 * V₂ 3 - V₁ 3 * V₂ 2),
      sq_nonneg (V₁ 3 * V₂ 1 - V₁ 1 * V₂ 3)]
  have h1_sp : 0 ≤ V₁ 1 ^ 2 + V₁ 2 ^ 2 + V₁ 3 ^ 2 := by positivity
  have h2_sp : 0 ≤ V₂ 1 ^ 2 + V₂ 2 ^ 2 + V₂ 3 ^ 2 := by positivity
  have hprod_lt : (V₁ 1 ^ 2 + V₁ 2 ^ 2 + V₁ 3 ^ 2) * (V₂ 1 ^ 2 + V₂ 2 ^ 2 + V₂ 3 ^ 2) <
      (V₁ 0 * V₂ 0) ^ 2 := by
    have hv1 : V₁ 1 ^ 2 + V₁ 2 ^ 2 + V₁ 3 ^ 2 < V₁ 0 ^ 2 := by linarith
    have hv2 : V₂ 1 ^ 2 + V₂ 2 ^ 2 + V₂ 3 ^ 2 < V₂ 0 ^ 2 := by linarith
    nlinarith [sq_pos_of_pos h1_fut, sq_pos_of_pos h2_fut]
  have hdot_sq : (V₁ 1 * V₂ 1 + V₁ 2 * V₂ 2 + V₁ 3 * V₂ 3) ^ 2 < (V₁ 0 * V₂ 0) ^ 2 :=
    lt_of_le_of_lt hcs hprod_lt
  have h0pos : 0 < V₁ 0 * V₂ 0 := mul_pos h1_fut h2_fut
  nlinarith

lemma spatialRot_mulVec_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 4 → ℝ) :
    ((spatialRot R).mulVec u) 0 = u 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, spatialRot_zero_zero, one_mul]
  have hzero : (∑ k : Fin 3, spatialRot R 0 k.succ * u k.succ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [spatialRot_zero_succ, zero_mul]
  rw [hzero, add_zero]

lemma fourVel3D_norm {κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    metricInner minkowskiEta3D (fourVel3D κ v) (fourVel3D κ v) = 1 := by
  rw [metricInner_minkowski3D_eq]
  change (1 / Real.cos κ) * (1 / Real.cos κ) -
    ((Real.sin κ * v 0 / Real.cos κ) * (Real.sin κ * v 0 / Real.cos κ) +
     (Real.sin κ * v 1 / Real.cos κ) * (Real.sin κ * v 1 / Real.cos κ) +
     (Real.sin κ * v 2 / Real.cos κ) * (Real.sin κ * v 2 / Real.cos κ)) = 1
  apply mul_right_cancel₀ (pow_ne_zero 2 hcos)
  calc ((1 / Real.cos κ) * (1 / Real.cos κ) -
          ((Real.sin κ * v 0 / Real.cos κ) * (Real.sin κ * v 0 / Real.cos κ) +
           (Real.sin κ * v 1 / Real.cos κ) * (Real.sin κ * v 1 / Real.cos κ) +
           (Real.sin κ * v 2 / Real.cos κ) * (Real.sin κ * v 2 / Real.cos κ))) *
        Real.cos κ ^ 2
      = (1 / Real.cos κ * Real.cos κ) ^ 2 -
          ((Real.sin κ * v 0 / Real.cos κ * Real.cos κ) ^ 2 +
           (Real.sin κ * v 1 / Real.cos κ * Real.cos κ) ^ 2 +
           (Real.sin κ * v 2 / Real.cos κ * Real.cos κ) ^ 2) := by ring
    _ = 1 ^ 2 - ((Real.sin κ * v 0) ^ 2 + (Real.sin κ * v 1) ^ 2 +
          (Real.sin κ * v 2) ^ 2) := by
        simp only [div_mul_cancel₀ _ hcos]
    _ = 1 - Real.sin κ ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    _ = 1 - Real.sin κ ^ 2 := by rw [hv]; ring
    _ = 1 * Real.cos κ ^ 2 := by linarith [Real.sin_sq_add_cos_sq κ]

lemma boost3D_preserves_future_timelike {κ₀ : ℝ} (hcos : Real.cos κ₀ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) {u : Fin 4 → ℝ}
    (hu_tl : 0 < metricInner minkowskiEta3D u u) (hu_fut : 0 < u 0) :
    0 < ((boost3D κ₀ v).mulVec u) 0 := by
  let γ : ℝ := 1 / |Real.cos κ₀|
  let s : ℝ := Real.sin κ₀
  let w : Fin 4 → ℝ := ![γ, -(γ * s * v 0), -(γ * s * v 1), -(γ * s * v 2)]
  have hw0 : 0 < w 0 := div_pos one_pos (abs_pos.mpr hcos)
  have hγs : γ ^ 2 * s ^ 2 = γ ^ 2 - 1 := gamma_sq_sin_sq hcos
  have hw_tl : metricInner minkowskiEta3D w w = 1 := by
    rw [metricInner_minkowski3D_eq]
    change γ * γ - ((-(γ * s * v 0)) * (-(γ * s * v 0)) +
      (-(γ * s * v 1)) * (-(γ * s * v 1)) +
      (-(γ * s * v 2)) * (-(γ * s * v 2))) = 1
    calc γ * γ - ((-(γ * s * v 0)) * (-(γ * s * v 0)) +
          (-(γ * s * v 1)) * (-(γ * s * v 1)) +
          (-(γ * s * v 2)) * (-(γ * s * v 2)))
        = γ ^ 2 - γ ^ 2 * s ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
      _ = γ ^ 2 - (γ ^ 2 - 1) * 1 := by rw [hγs, hv]
      _ = 1 := by ring
  have hmul : ((boost3D κ₀ v).mulVec u) 0 = metricInner minkowskiEta3D w u := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_three,
      metricInner_minkowski3D_eq]
    simp only [boost3D, boost3DAlg_zero_zero, boost3DAlg_zero_succ]
    change γ * u 0 +
        (γ * s * v 0 * u 1 + γ * s * v 1 * u 2 + γ * s * v 2 * u 3) =
      γ * u 0 -
        ((-(γ * s * v 0)) * u 1 + (-(γ * s * v 1)) * u 2 + (-(γ * s * v 2)) * u 3)
    ring
  rw [hmul]
  exact future_timelike_inner_pos (by linarith) hw0 hu_tl hu_fut

end

/-! ## 定義6.1 (1+3)次元順時部分群の向き荷保存 -/
@[expose] public section

noncomputable def fourVelOrientationCharge (u : Fin 4 → ℝ) : ℝ :=
  if 0 < u 0 then 1 else if u 0 < 0 then -1 else 0

lemma fourVelOrientationCharge_fourVel3D (κ : ℝ) (v : Fin 3 → ℝ) :
    fourVelOrientationCharge (fourVel3D κ v) = orientationCharge κ := by
  simp [fourVelOrientationCharge, orientationCharge, fourVel3D]

theorem so13_plus_preserves_future_timelike {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hBeta : Bᵀ * minkowskiEta3D * B = minkowskiEta3D) (hBdet : B.det = 1)
    (hB00 : 1 ≤ B 0 0) {u : Fin 4 → ℝ}
    (hu_tl : 0 < metricInner minkowskiEta3D u u) (hu_fut : 0 < u 0) :
    0 < (B.mulVec u) 0 := by
  obtain ⟨κ₀, v, R, _, _, hcosκ₀_pos, hv, hR, _, hB_eq⟩ :=
    so13_plus_polar_decomposition hBeta hBdet hB00
  rw [hB_eq, ← Matrix.mulVec_mulVec]
  have hu'_tl : 0 < metricInner minkowskiEta3D
      ((spatialRot R).mulVec u) ((spatialRot R).mulVec u) := by
    rw [← metricInner_pullback, spatialRot_preserves_eta hR]
    exact hu_tl
  have hu'_fut : 0 < ((spatialRot R).mulVec u) 0 := by
    rwa [spatialRot_mulVec_zero]
  exact boost3D_preserves_future_timelike hcosκ₀_pos.ne' hv hu'_tl hu'_fut

theorem so13_plus_preserves_past_timelike {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hBeta : Bᵀ * minkowskiEta3D * B = minkowskiEta3D) (hBdet : B.det = 1)
    (hB00 : 1 ≤ B 0 0) {u : Fin 4 → ℝ}
    (hu_tl : 0 < metricInner minkowskiEta3D u u) (hu_past : u 0 < 0) :
    (B.mulVec u) 0 < 0 := by
  have hneg_tl : 0 < metricInner minkowskiEta3D (-u) (-u) := by
    rw [metricInner_minkowski3D_eq] at hu_tl ⊢
    simpa using hu_tl
  have hneg_fut : 0 < (-u) 0 := by
    change 0 < -u 0
    linarith
  have hpos := so13_plus_preserves_future_timelike hBeta hBdet hB00 hneg_tl hneg_fut
  have hneg_mul : (B.mulVec (-u)) 0 = -(B.mulVec u) 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linarith

theorem so13_plus_preserves_orientationCharge {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hBeta : Bᵀ * minkowskiEta3D * B = minkowskiEta3D) (hBdet : B.det = 1)
    (hB00 : 1 ≤ B 0 0) {u : Fin 4 → ℝ}
    (hu_tl : 0 < metricInner minkowskiEta3D u u) :
    fourVelOrientationCharge (B.mulVec u) = fourVelOrientationCharge u := by
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [metricInner_minkowski3D_eq, h0] at hu_tl
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  rcases lt_or_gt_of_ne hu0_ne with hu_past | hu_fut
  · have hBu_past : (B.mulVec u) 0 < 0 :=
      so13_plus_preserves_past_timelike hBeta hBdet hB00 hu_tl hu_past
    have h1 : ¬ 0 < (B.mulVec u) 0 := not_lt.mpr hBu_past.le
    have h2 : ¬ 0 < u 0 := not_lt.mpr hu_past.le
    simp [fourVelOrientationCharge, hBu_past, hu_past, h1, h2]
  · have hBu_fut : 0 < (B.mulVec u) 0 :=
      so13_plus_preserves_future_timelike hBeta hBdet hB00 hu_tl hu_fut
    simp [fourVelOrientationCharge, hBu_fut, hu_fut]

end

/-! ## 定義6.1 有向質量と(1+3)次元向き荷乗法則 -/
@[expose] public section

noncomputable def directedMass (m₀ κ : ℝ) : ℝ :=
  orientationCharge κ * m₀

theorem directedMass_transform {m₀ κ_L κ κ₁₂ : ℝ}
    (hε : orientationCharge κ₁₂ = orientationCharge κ_L * orientationCharge κ) :
    directedMass m₀ κ₁₂ = orientationCharge κ_L * directedMass m₀ κ := by
  simp [directedMass, hε, mul_assoc]

theorem so13_orientationCharge_mul_law {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (hdet : Λ.det = 1)
    {u : Fin 4 → ℝ} (hu_tl : 0 < metricInner minkowskiEta3D u u) :
    fourVelOrientationCharge (Λ.mulVec u) =
      fourVelOrientationCharge (Λ.mulVec restFourVel3D) *
        fourVelOrientationCharge u := by
  obtain ⟨⟨ε, B⟩, ⟨hε, ⟨hBeta, hBdet, hB00⟩, hΛ⟩, _⟩ :=
    so13_direct_product_decomp heta hdet
  have hΛ0 : (Λ.mulVec restFourVel3D) 0 = Λ 0 0 := by
    simp [restFourVel3D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rcases hε with rfl | rfl
  · have hΛB : Λ = B := by simpa using hΛ
    have hpos : 0 < (Λ.mulVec restFourVel3D) 0 := by
      rw [hΛ0, hΛB]
      linarith
    have hεL : fourVelOrientationCharge (Λ.mulVec restFourVel3D) = 1 := by
      simp [fourVelOrientationCharge, hpos]
    rw [hεL, one_mul, hΛB]
    exact so13_plus_preserves_orientationCharge hBeta hBdet hB00 hu_tl
  · have hΛ00 : Λ 0 0 = -B 0 0 := by
      simpa using Matrix.ext_iff.mpr hΛ 0 0
    have hneg : (Λ.mulVec restFourVel3D) 0 < 0 := by
      rw [hΛ0, hΛ00]
      linarith
    have hnot : ¬ 0 < (Λ.mulVec restFourVel3D) 0 := not_lt.mpr hneg.le
    have hεL : fourVelOrientationCharge (Λ.mulVec restFourVel3D) = -1 := by
      simp [fourVelOrientationCharge, hneg, hnot]
    have hneg_comp : (Λ.mulVec u) 0 = -(B.mulVec u) 0 := by
      rw [hΛ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
    have hneg_charge :
        fourVelOrientationCharge (Λ.mulVec u) = -fourVelOrientationCharge (B.mulVec u) := by
      simp only [fourVelOrientationCharge, hneg_comp]
      rcases lt_trichotomy ((B.mulVec u) 0) 0 with h1 | h2 | h3
      · have h1' : ¬ 0 < (B.mulVec u) 0 := by linarith
        have h2' : 0 < -(B.mulVec u) 0 := by linarith
        simp [h1, h1', h2']
      · simp [h2]
      · have h2' : -(B.mulVec u) 0 < 0 := by linarith
        have h3' : ¬ 0 < -(B.mulVec u) 0 := by linarith
        simp [h3, h2', h3']
    rw [hεL, hneg_charge, so13_plus_preserves_orientationCharge hBeta hBdet hB00 hu_tl]
    ring

lemma lorentz3D_spatialRot_orientationCharge {κ_L : ℝ} (hcos : Real.cos κ_L ≠ 0)
    (v_L : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    fourVelOrientationCharge ((lorentz3D κ_L v_L * spatialRot R).mulVec restFourVel3D) =
      orientationCharge κ_L := by
  have hrot : (spatialRot R).mulVec restFourVel3D = restFourVel3D := by
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [spatialRot_mulVec_zero]
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, spatialRot_succ_zero,
        zero_mul, zero_add]
      have hzero : (∑ k : Fin 3, spatialRot R i.succ k.succ * restFourVel3D k.succ) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : restFourVel3D k.succ = 0 := by
          fin_cases k <;> rfl
        rw [hk, mul_zero]
      rw [hzero]
      fin_cases i <;> rfl
  rw [← Matrix.mulVec_mulVec, hrot, lorentz3D_mulVec_rest hcos v_L,
    fourVelOrientationCharge_fourVel3D]

theorem directedMass_transform_so13 {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (hdet : Λ.det = 1)
    {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    fourVelOrientationCharge (Λ.mulVec (fourVel3D κ v)) * m₀ =
      fourVelOrientationCharge (Λ.mulVec restFourVel3D) * directedMass m₀ κ := by
  have hu_tl : 0 < metricInner minkowskiEta3D (fourVel3D κ v) (fourVel3D κ v) := by
    rw [fourVel3D_norm hcos hv]
    norm_num
  rw [so13_orientationCharge_mul_law heta hdet hu_tl,
    fourVelOrientationCharge_fourVel3D, directedMass, mul_assoc]

end

/-! ## 定理6.2・6.3 作用不変性・エネルギー運動量 -/
@[expose] public section

noncomputable def freeLagrangian1D (m₀ κ : ℝ) : ℝ :=
  -directedMass m₀ κ * Real.cos κ

noncomputable def energy1D (m₀ κ : ℝ) : ℝ :=
  directedMass m₀ κ / Real.cos κ

noncomputable def momentum1D (m₀ κ : ℝ) : ℝ :=
  energy1D m₀ κ * Real.sin κ

noncomputable def properMom1D (m₀ κ : ℝ) : Fin 2 → ℝ :=
  ![directedMass m₀ κ, momentum1D m₀ κ]

noncomputable def fourMomentum1D (m₀ κ : ℝ) : Fin 2 → ℝ :=
  directedMass m₀ κ • fourVel1D κ

noncomputable def antiAccFourMom (m₀ a s : ℝ) : Fin 2 → ℝ :=
  (-m₀) • antiAccFourVel a s

noncomputable def antiAccFourForce (m₀ a s : ℝ) : Fin 2 → ℝ :=
  ![m₀ * a * Real.sinh (a * s), -m₀ * a * Real.cosh (a * s)]

theorem action_integrand_pos_inv {m₀ κ dsNorm : ℝ} (hcos : Real.cos κ ≠ 0)
    (hm : 0 < m₀) (hds : 0 < dsNorm) :
    directedMass m₀ κ * (orientationCharge κ * dsNorm) = m₀ * dsNorm ∧
      0 < directedMass m₀ κ * (orientationCharge κ * dsNorm) := by
  have heq : directedMass m₀ κ * (orientationCharge κ * dsNorm) = m₀ * dsNorm := by
    calc directedMass m₀ κ * (orientationCharge κ * dsNorm)
        = (orientationCharge κ) ^ 2 * (m₀ * dsNorm) := by simp [directedMass]; ring
      _ = m₀ * dsNorm := by rw [orientationCharge_sq hcos]; ring
  exact ⟨heq, by rw [heq]; exact mul_pos hm hds⟩

theorem freeLagrangian1D_eq (m₀ κ : ℝ) :
    freeLagrangian1D m₀ κ = -m₀ * |Real.cos κ| := by
  rw [freeLagrangian1D, directedMass, abs_cos_eq_orientationCharge_mul_cos]
  ring

theorem energy1D_eq_div_abs {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    energy1D m₀ κ = m₀ / |Real.cos κ| := by
  have habs : |Real.cos κ| ≠ 0 := abs_ne_zero.mpr hcos
  rw [energy1D, directedMass]
  field_simp [hcos, habs]
  calc orientationCharge κ * m₀ * |Real.cos κ|
      = orientationCharge κ ^ 2 * m₀ * Real.cos κ := by
          rw [abs_cos_eq_orientationCharge_mul_cos]; ring
    _ = m₀ * Real.cos κ := by rw [orientationCharge_sq hcos]; ring

theorem energy1D_pos {m₀ κ : ℝ} (hm : 0 < m₀) (hcos : Real.cos κ ≠ 0) :
    0 < energy1D m₀ κ := by
  rw [energy1D_eq_div_abs hcos]
  exact div_pos hm (abs_pos.mpr hcos)

theorem fourMomentum1D_eq (m₀ κ : ℝ) :
    fourMomentum1D m₀ κ = ![energy1D m₀ κ, momentum1D m₀ κ] := by
  ext i
  fin_cases i
  · change directedMass m₀ κ * (1 / Real.cos κ) = directedMass m₀ κ / Real.cos κ
    ring
  · change directedMass m₀ κ * (Real.sin κ / Real.cos κ) =
      directedMass m₀ κ / Real.cos κ * Real.sin κ
    ring

theorem properMom1D_inner_propVec {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    properMom1D m₀ κ 0 * propVec1D κ 0 + properMom1D m₀ κ 1 * propVec1D κ 1 =
      energy1D m₀ κ := by
  simp [properMom1D, propVec1D, momentum1D, energy1D]
  field_simp [hcos]
  have hsc : Real.cos κ ^ 2 + Real.sin κ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq κ]
  rw [hsc, mul_one]

theorem dispersion_relation_1D {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    directedMass m₀ κ ^ 2 + momentum1D m₀ κ ^ 2 = energy1D m₀ κ ^ 2 ∧
      minkowskiInner1D (fourMomentum1D m₀ κ) (fourMomentum1D m₀ κ) = m₀ ^ 2 := by
  have h1 : directedMass m₀ κ ^ 2 + momentum1D m₀ κ ^ 2 = energy1D m₀ κ ^ 2 := by
    simp [momentum1D, energy1D]
    field_simp [hcos]
    have hsc : Real.cos κ ^ 2 + Real.sin κ ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq κ]
    rw [hsc, mul_one]
  have h2 : minkowskiInner1D (fourMomentum1D m₀ κ) (fourMomentum1D m₀ κ) = m₀ ^ 2 := by
    have hm2 : directedMass m₀ κ ^ 2 = m₀ ^ 2 := by
      calc directedMass m₀ κ ^ 2
          = orientationCharge κ ^ 2 * m₀ ^ 2 := by simp [directedMass]; ring
        _ = m₀ ^ 2 := by rw [orientationCharge_sq hcos]; ring
    rw [fourMomentum1D_eq]
    simp only [minkowskiInner1D, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨h1, h2⟩

theorem fourMomentum1D_transform {m₀ κ_L κ κ₁₂ : ℝ}
    (hL : Real.cos κ_L ≠ 0) (hκ : Real.cos κ ≠ 0)
    (hcos : Real.cos κ₁₂ = Real.cos κ * Real.cos κ_L / (1 + Real.sin κ * Real.sin κ_L))
    (hsin : Real.sin κ₁₂ = (Real.sin κ + Real.sin κ_L) / (1 + Real.sin κ * Real.sin κ_L)) :
    fourMomentum1D m₀ κ₁₂ =
      orientationCharge κ_L • (lorentz1D κ_L).mulVec (fourMomentum1D m₀ κ) := by
  have hε : orientationCharge κ₁₂ = orientationCharge κ * orientationCharge κ_L :=
    orientationCharge_mul_law hκ hL hcos
  have hLmul : lorentz1D κ_L * lorentz1D κ = lorentz1D κ₁₂ :=
    lorentz1D_mul_eq_of_vel_add hκ hL hcos hsin
  have hvel : (lorentz1D κ_L).mulVec (fourVel1D κ) = fourVel1D κ₁₂ := by
    rw [← lorentz1D_mulVec_rest κ, Matrix.mulVec_mulVec, hLmul, lorentz1D_mulVec_rest κ₁₂]
  rw [fourMomentum1D, fourMomentum1D, Matrix.mulVec_smul, hvel, smul_smul]
  congr 1
  simp [directedMass, hε]
  ring

end

/-! ## 定理6.3補足 Lagrange導出と2体崩壊質量欠損 -/
@[expose] public section

theorem hasDerivAt_freeLagrangian1D_vel_implicit {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0)
    {c : ℝ → ℝ} {c' : ℝ}
    (hc_val : c (Real.sin κ) = Real.cos κ)
    (hc_unit : ∀ v : ℝ, |v| < 1 → c v ^ 2 + v ^ 2 = 1)
    (hc_deriv : HasDerivAt c c' (Real.sin κ)) :
    HasDerivAt (fun v : ℝ => -directedMass m₀ κ * c v)
      (momentum1D m₀ κ) (Real.sin κ) := by
  have hpow_c : HasDerivAt (fun x : ℝ => x ^ 2) (2 * c (Real.sin κ)) (c (Real.sin κ)) := by
    simpa using hasDerivAt_pow 2 (c (Real.sin κ))
  have hc_sq : HasDerivAt (fun v : ℝ => c v ^ 2) (2 * c (Real.sin κ) * c') (Real.sin κ) :=
    hpow_c.comp (Real.sin κ) hc_deriv
  have hv_sq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * Real.sin κ) (Real.sin κ) := by
    simpa using hasDerivAt_pow 2 (Real.sin κ)
  have hsin_lt : |Real.sin κ| < 1 := by
    have hsq : |Real.sin κ| ^ 2 < 1 := by
      rw [sq_abs]
      exact sin_sq_lt_one_of_cos_ne_zero hcos
    nlinarith [abs_nonneg (Real.sin κ)]
  have hev : Filter.EventuallyEq (nhds (Real.sin κ))
      (fun v : ℝ => c v ^ 2 + v ^ 2) (fun _ : ℝ => (1 : ℝ)) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨1 - |Real.sin κ|, by linarith, fun {y} hy => ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    have hy_lt : |y| < 1 := by
      rw [abs_lt]
      rcases le_or_gt 0 (Real.sin κ) with hs | hs
      · rw [abs_of_nonneg hs] at hy hsin_lt
        constructor <;> linarith
      · rw [abs_of_neg hs] at hy hsin_lt
        constructor <;> linarith
    exact hc_unit y hy_lt
  have hadd : HasDerivAt (fun v : ℝ => c v ^ 2 + v ^ 2)
      (2 * c (Real.sin κ) * c' + 2 * Real.sin κ) (Real.sin κ) :=
    hc_sq.add hv_sq
  have hsum' : HasDerivAt (fun _ : ℝ => (1 : ℝ))
      (2 * c (Real.sin κ) * c' + 2 * Real.sin κ) (Real.sin κ) :=
    hadd.congr_of_eventuallyEq hev.symm
  have hzero : 2 * c (Real.sin κ) * c' + 2 * Real.sin κ = 0 :=
    hsum'.unique (hasDerivAt_const (Real.sin κ) (1 : ℝ))
  rw [hc_val] at hzero
  have hc' : c' = -(Real.sin κ / Real.cos κ) := by
    have hmul : c' * Real.cos κ = -Real.sin κ := by linarith
    rw [eq_neg_iff_add_eq_zero]
    have h1 : (c' + Real.sin κ / Real.cos κ) * Real.cos κ = 0 := by
      calc (c' + Real.sin κ / Real.cos κ) * Real.cos κ
          = c' * Real.cos κ + Real.sin κ / Real.cos κ * Real.cos κ := by ring
        _ = c' * Real.cos κ + Real.sin κ := by rw [div_mul_cancel₀ _ hcos]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h3
    · exact h2
    · exact absurd h3 hcos
  have hL := hc_deriv.const_mul (-directedMass m₀ κ)
  refine hL.congr_deriv ?_
  rw [hc', momentum1D, energy1D]
  ring

theorem hasDerivAt_freeLagrangian1D_vel {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    HasDerivAt (fun v : ℝ => -m₀ * Real.sqrt (1 - v ^ 2))
      (momentum1D m₀ κ) (Real.sin κ) := by
  have h1mc : 1 - Real.sin κ ^ 2 = Real.cos κ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq κ]
  have hsq_ne : 1 - Real.sin κ ^ 2 ≠ 0 := by
    rw [h1mc]
    exact pow_ne_zero 2 hcos
  have hsqrt : Real.sqrt (1 - Real.sin κ ^ 2) = |Real.cos κ| := by
    rw [h1mc, Real.sqrt_sq_eq_abs]
  have hpow : HasDerivAt (fun v : ℝ => v ^ 2) (2 * Real.sin κ) (Real.sin κ) := by
    simpa using hasDerivAt_pow 2 (Real.sin κ)
  have hsub : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * Real.sin κ)) (Real.sin κ) :=
    ((hasDerivAt_const (Real.sin κ) (1 : ℝ)).sub hpow).congr_deriv (by ring)
  have hcomp := (hsub.sqrt hsq_ne).const_mul (-m₀)
  refine hcomp.congr_deriv ?_
  rw [hsqrt, momentum1D, energy1D_eq_div_abs hcos]
  calc -m₀ * (-(2 * Real.sin κ) / (2 * |Real.cos κ|))
      = 2 * (m₀ * Real.sin κ) / (2 * |Real.cos κ|) := by ring
    _ = m₀ * Real.sin κ / |Real.cos κ| :=
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
    _ = m₀ / |Real.cos κ| * Real.sin κ := by ring

theorem legendre_energy1D {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    momentum1D m₀ κ * Real.sin κ - freeLagrangian1D m₀ κ = energy1D m₀ κ := by
  have hsc : Real.sin κ ^ 2 + Real.cos κ ^ 2 = 1 := Real.sin_sq_add_cos_sq κ
  calc momentum1D m₀ κ * Real.sin κ - freeLagrangian1D m₀ κ
      = directedMass m₀ κ * (Real.sin κ ^ 2 + Real.cos κ ^ 2) / Real.cos κ := by
          simp only [momentum1D, energy1D, freeLagrangian1D]
          field_simp [hcos]
          ring
    _ = directedMass m₀ κ / Real.cos κ := by rw [hsc, mul_one]
    _ = energy1D m₀ κ := rfl

theorem two_body_decay_mass_defect {M m₀ κ : ℝ}
    (hm : 0 < m₀) (hcos_pos : 0 < Real.cos κ) (hsin_ne : Real.sin κ ≠ 0)
    (hE : M = 2 * energy1D m₀ κ) :
    0 < M - 2 * directedMass m₀ κ := by
  have hcos_lt : Real.cos κ < 1 := by
    have hsin_pos : 0 < Real.sin κ ^ 2 := sq_pos_of_ne_zero hsin_ne
    have hcos_sq : Real.cos κ ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq κ]
    nlinarith
  have hm_eq : directedMass m₀ κ = m₀ := by
    simp [directedMass, orientationCharge_of_pos hcos_pos]
  have hdiff : energy1D m₀ κ - directedMass m₀ κ = m₀ * (1 - Real.cos κ) / Real.cos κ := by
    rw [energy1D, hm_eq]
    field_simp [hcos_pos.ne']
  have hpos : 0 < energy1D m₀ κ - directedMass m₀ κ := by
    rw [hdiff]
    exact div_pos (mul_pos hm (by linarith)) hcos_pos
  linarith

end

/-! ## 命題6.4・定理6.5 多粒子系・正常加速・対消滅 -/
@[expose] public section

theorem photon_anti_rest_inv (pγ : Fin 2 → ℝ) :
    orientationCharge Real.pi • (lorentz1D Real.pi).mulVec pγ = pγ := by
  ext i
  fin_cases i
  all_goals
    simp [orientationCharge_pi, lorentz1D_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem multiparticle_fourMomentum_linear {n : ℕ} (κ_L : ℝ) (p : Fin n → (Fin 2 → ℝ)) :
    (∑ k : Fin n, orientationCharge κ_L • (lorentz1D κ_L).mulVec (p k)) =
      orientationCharge κ_L • (lorentz1D κ_L).mulVec (∑ k : Fin n, p k) := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

theorem lorentz1D_pseudoVec_preserves_inner {κ_L : ℝ} (hL : Real.cos κ_L ≠ 0) (P : Fin 2 → ℝ) :
    minkowskiInner1D (orientationCharge κ_L • (lorentz1D κ_L).mulVec P)
      (orientationCharge κ_L • (lorentz1D κ_L).mulVec P) = minkowskiInner1D P P := by
  have hε2 : orientationCharge κ_L ^ 2 = 1 := orientationCharge_sq hL
  simp [minkowskiInner1D, lorentz1D, dotProduct, Fin.sum_univ_two]
  field_simp [hL]
  have hsc : Real.cos κ_L ^ 2 = 1 - Real.sin κ_L ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq κ_L]
  rw [hε2, hsc]
  ring

lemma hasDerivAt_cosh_mul (a s : ℝ) :
    HasDerivAt (fun τ => Real.cosh (a * τ)) (a * Real.sinh (a * s)) s := by
  have hlin1 : HasDerivAt (fun τ => a * τ) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hlin2 : HasDerivAt (fun τ => -(a * τ)) (-a) s := hlin1.neg
  have h1 := (Real.hasDerivAt_exp (a * s)).comp s hlin1
  have h2 := (Real.hasDerivAt_exp (-(a * s))).comp s hlin2
  have h3 := (h1.add h2).div_const 2
  convert h3 using 1
  · ext τ
    simp [Real.cosh_eq]
  · rw [Real.sinh_eq]
    ring

lemma hasDerivAt_sinh_mul (a s : ℝ) :
    HasDerivAt (fun τ => Real.sinh (a * τ)) (a * Real.cosh (a * s)) s := by
  have hlin1 : HasDerivAt (fun τ => a * τ) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hlin2 : HasDerivAt (fun τ => -(a * τ)) (-a) s := hlin1.neg
  have h1 := (Real.hasDerivAt_exp (a * s)).comp s hlin1
  have h2 := (Real.hasDerivAt_exp (-(a * s))).comp s hlin2
  have h3 := (h1.sub h2).div_const 2
  convert h3 using 1
  · ext τ
    simp [Real.sinh_eq]
  · rw [Real.cosh_eq]
    ring

theorem hasDerivAt_antiAccFourMom_0 (m₀ a s : ℝ) :
    HasDerivAt (fun τ => antiAccFourMom m₀ a τ 0) (antiAccFourForce m₀ a s 0) s := by
  have h0 : HasDerivAt (fun τ => m₀ * Real.cosh (a * τ)) (m₀ * (a * Real.sinh (a * s))) s :=
    (hasDerivAt_cosh_mul a s).const_mul m₀
  have hfun : (fun τ => m₀ * Real.cosh (a * τ)) = fun τ => antiAccFourMom m₀ a τ 0 := by
    ext τ
    simp [antiAccFourMom, antiAccFourVel]
  rw [hfun] at h0
  refine h0.congr_deriv ?_
  simp [antiAccFourForce, mul_assoc]

theorem hasDerivAt_antiAccFourMom_1 (m₀ a s : ℝ) :
    HasDerivAt (fun τ => antiAccFourMom m₀ a τ 1) (antiAccFourForce m₀ a s 1) s := by
  have h1 : HasDerivAt (fun τ => (-m₀) * Real.sinh (a * τ)) ((-m₀) * (a * Real.cosh (a * s))) s :=
    (hasDerivAt_sinh_mul a s).const_mul (-m₀)
  have hfun : (fun τ => (-m₀) * Real.sinh (a * τ)) = fun τ => antiAccFourMom m₀ a τ 1 := by
    ext τ
    simp [antiAccFourMom, antiAccFourVel]
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  simp [antiAccFourForce]
  ring

theorem antiAccThreeForce_const (m₀ a s : ℝ) :
    (-1 / Real.cosh (a * s)) * antiAccFourForce m₀ a s 1 = m₀ * a := by
  have hcosh : Real.cosh (a * s) ≠ 0 := (Real.cosh_pos (a * s)).ne'
  simp [antiAccFourForce]
  field_simp [hcosh]

theorem antiAccFourForce_norm (m₀ a s : ℝ) :
    minkowskiInner1D (antiAccFourForce m₀ a s) (antiAccFourForce m₀ a s) = -(m₀ ^ 2 * a ^ 2) := by
  have hch : Real.cosh (a * s) ^ 2 - Real.sinh (a * s) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (a * s)
  simp only [minkowskiInner1D, antiAccFourForce, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc m₀ * a * Real.sinh (a * s) * (m₀ * a * Real.sinh (a * s)) -
        (-m₀ * a * Real.cosh (a * s)) * (-m₀ * a * Real.cosh (a * s))
      = -(m₀ ^ 2 * a ^ 2 * (Real.cosh (a * s) ^ 2 - Real.sinh (a * s) ^ 2)) := by ring
    _ = -(m₀ ^ 2 * a ^ 2) := by rw [hch]; ring

theorem pair_annihilation_inv_mass_ge {m₀ κ₁ κ₂ : ℝ} (hm : 0 < m₀)
    (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0) :
    4 * m₀ ^ 2 ≤
      minkowskiInner1D (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂)
        (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂) := by
  have ha1 : 0 < |Real.cos κ₁| := abs_pos.mpr h₁
  have ha2 : 0 < |Real.cos κ₂| := abs_pos.mpr h₂
  have hprod_pos : 0 < |Real.cos κ₁| * |Real.cos κ₂| := mul_pos ha1 ha2
  have hs1 : Real.sin κ₁ ^ 2 < 1 := sin_sq_lt_one_of_cos_ne_zero h₁
  have hs2 : Real.sin κ₂ ^ 2 < 1 := sin_sq_lt_one_of_cos_ne_zero h₂
  have h1ms_pos : 0 < 1 - Real.sin κ₁ * Real.sin κ₂ := by
    have hsq : 0 ≤ (Real.sin κ₁ - Real.sin κ₂) ^ 2 := sq_nonneg _
    nlinarith
  have hcs : |Real.cos κ₁| * |Real.cos κ₂| ≤ 1 - Real.sin κ₁ * Real.sin κ₂ := by
    have hsq_diff :
        (|Real.cos κ₁| * |Real.cos κ₂|) ^ 2 ≤ (1 - Real.sin κ₁ * Real.sin κ₂) ^ 2 := by
      have hc1 : |Real.cos κ₁| ^ 2 = 1 - Real.sin κ₁ ^ 2 := by
        rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq κ₁]
      have hc2 : |Real.cos κ₂| ^ 2 = 1 - Real.sin κ₂ ^ 2 := by
        rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq κ₂]
      have hid : (1 - Real.sin κ₁ * Real.sin κ₂) ^ 2 - (|Real.cos κ₁| * |Real.cos κ₂|) ^ 2 =
          (Real.sin κ₁ - Real.sin κ₂) ^ 2 := by
        calc (1 - Real.sin κ₁ * Real.sin κ₂) ^ 2 - (|Real.cos κ₁| * |Real.cos κ₂|) ^ 2
            = (1 - Real.sin κ₁ * Real.sin κ₂) ^ 2 -
                |Real.cos κ₁| ^ 2 * |Real.cos κ₂| ^ 2 := by ring
          _ = (1 - Real.sin κ₁ * Real.sin κ₂) ^ 2 -
                (1 - Real.sin κ₁ ^ 2) * (1 - Real.sin κ₂ ^ 2) := by rw [hc1, hc2]
          _ = (Real.sin κ₁ - Real.sin κ₂) ^ 2 := by ring
      nlinarith [sq_nonneg (Real.sin κ₁ - Real.sin κ₂)]
    nlinarith
  have hinner :
      minkowskiInner1D (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂)
        (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂) =
        2 * m₀ ^ 2 +
          2 * m₀ ^ 2 *
            ((1 - Real.sin κ₁ * Real.sin κ₂) / (|Real.cos κ₁| * |Real.cos κ₂|)) := by
    have hp1 := (dispersion_relation_1D (m₀ := m₀) h₁).2
    have hp2 := (dispersion_relation_1D (m₀ := m₀) h₂).2
    have hbilin :
        minkowskiInner1D (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂)
          (fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂) =
          minkowskiInner1D (fourMomentum1D m₀ κ₁) (fourMomentum1D m₀ κ₁) +
          minkowskiInner1D (fourMomentum1D m₀ κ₂) (fourMomentum1D m₀ κ₂) +
          2 * minkowskiInner1D (fourMomentum1D m₀ κ₁) (fourMomentum1D m₀ κ₂) := by
      simp [minkowskiInner1D]
      ring
    rw [hbilin, hp1, hp2, fourMomentum1D_eq, fourMomentum1D_eq]
    simp only [minkowskiInner1D, Matrix.cons_val_zero, Matrix.cons_val_one, momentum1D,
      energy1D_eq_div_abs h₁, energy1D_eq_div_abs h₂]
    field_simp [ha1.ne', ha2.ne']
    ring
  rw [hinner]
  have hratio : 1 ≤ (1 - Real.sin κ₁ * Real.sin κ₂) / (|Real.cos κ₁| * |Real.cos κ₂|) :=
    (one_le_div hprod_pos).mpr hcs
  nlinarith [sq_pos_of_pos hm]

theorem pair_annihilation_forbids_single_photon {m₀ κ₁ κ₂ : ℝ} {pγ : Fin 2 → ℝ}
    (hm : 0 < m₀) (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hγ : minkowskiInner1D pγ pγ = 0) :
    fourMomentum1D m₀ κ₁ + fourMomentum1D m₀ κ₂ ≠ pγ := by
  intro heq
  have hge := pair_annihilation_inv_mass_ge hm h₁ h₂
  rw [heq, hγ] at hge
  nlinarith [sq_pos_of_pos hm]

theorem pair_annihilation_cm_rest (m₀ : ℝ) :
    orientationCharge 0 + orientationCharge Real.pi = 0 ∧
      fourMomentum1D m₀ 0 + fourMomentum1D m₀ Real.pi = ![2 * m₀, 0] := by
  constructor
  · rw [orientationCharge_zero, orientationCharge_pi]
    ring
  · ext i
    fin_cases i
    all_goals
      simp [fourMomentum1D, directedMass, fourVel1D, orientationCharge_zero,
        orientationCharge_pi, Real.cos_pi, Real.sin_pi]
    ring

end

/-! ## 定理6.3・命題6.4 (1+3)次元4元運動量と多粒子変換 -/
@[expose] public section

noncomputable def fourMomentum3D (m₀ κ : ℝ) (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  directedMass m₀ κ • fourVel3D κ v

lemma metricInner_smul (g : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ) (u v : Fin 4 → ℝ) :
    metricInner g (a • u) (b • v) = a * b * metricInner g u v := by
  simp only [metricInner, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

theorem dispersion_relation_3D {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    metricInner minkowskiEta3D (fourMomentum3D m₀ κ v) (fourMomentum3D m₀ κ v) = m₀ ^ 2 := by
  rw [fourMomentum3D, metricInner_smul, fourVel3D_norm hcos hv]
  calc directedMass m₀ κ * directedMass m₀ κ * 1
      = orientationCharge κ ^ 2 * m₀ ^ 2 := by simp [directedMass]; ring
    _ = m₀ ^ 2 := by rw [orientationCharge_sq hcos]; ring

theorem fourMomentum3D_energy_eq {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) (v : Fin 3 → ℝ) :
    fourMomentum3D m₀ κ v 0 = m₀ / |Real.cos κ| := by
  change directedMass m₀ κ * (1 / Real.cos κ) = m₀ / |Real.cos κ|
  have h : directedMass m₀ κ * (1 / Real.cos κ) = energy1D m₀ κ := by
    simp [energy1D]
    ring
  rw [h, energy1D_eq_div_abs hcos]

theorem fourMomentum3D_energy_pos {m₀ κ : ℝ} (hm : 0 < m₀) (hcos : Real.cos κ ≠ 0)
    (v : Fin 3 → ℝ) :
    0 < fourMomentum3D m₀ κ v 0 := by
  rw [fourMomentum3D_energy_eq hcos v]
  exact div_pos hm (abs_pos.mpr hcos)

theorem fourMomentum3D_transform_so13 {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (hdet : Λ.det = 1)
    {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (fourVelOrientationCharge (Λ.mulVec (fourVel3D κ v)) * m₀) •
        Λ.mulVec (fourVel3D κ v) =
      fourVelOrientationCharge (Λ.mulVec restFourVel3D) •
        Λ.mulVec (fourMomentum3D m₀ κ v) := by
  rw [directedMass_transform_so13 heta hdet hcos hv, fourMomentum3D,
    Matrix.mulVec_smul, smul_smul]

theorem photon_anti_rest_inv_3D (v : Fin 3 → ℝ) (pγ : Fin 4 → ℝ) :
    orientationCharge Real.pi • (lorentz3D Real.pi v).mulVec pγ = pγ := by
  rw [orientationCharge_pi, lorentz3D_pi]
  ext μ
  fin_cases μ
  all_goals simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem multiparticle_fourMomentum_linear_3D {n : ℕ}
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ε_L : ℝ) (p : Fin n → (Fin 4 → ℝ)) :
    (∑ k : Fin n, ε_L • Λ.mulVec (p k)) = ε_L • Λ.mulVec (∑ k : Fin n, p k) := by
  ext μ
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  calc (∑ k : Fin n, ε_L * ∑ ν : Fin 4, Λ μ ν * p k ν)
      = ε_L * ∑ k : Fin n, ∑ ν : Fin 4, Λ μ ν * p k ν := by rw [← Finset.mul_sum]
    _ = ε_L * ∑ ν : Fin 4, ∑ k : Fin n, Λ μ ν * p k ν := by rw [Finset.sum_comm]
    _ = ε_L * ∑ ν : Fin 4, Λ μ ν * ∑ k : Fin n, p k ν := by
          congr 1
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [← Finset.mul_sum]

theorem so13_pseudoVec_preserves_inner {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (heta : Λᵀ * minkowskiEta3D * Λ = minkowskiEta3D) (P Q : Fin 4 → ℝ) :
    let ε_L := fourVelOrientationCharge (Λ.mulVec restFourVel3D)
    metricInner minkowskiEta3D (ε_L • Λ.mulVec P) (ε_L • Λ.mulVec Q) =
      metricInner minkowskiEta3D P Q := by
  intro ε_L
  have hΛ0 : (Λ.mulVec restFourVel3D) 0 = Λ 0 0 := by
    simp [restFourVel3D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hεsq : ε_L ^ 2 = 1 := by
    rcases so13_time_component_ge_one heta with hpos | hneg
    · have h1 : ε_L = 1 := by
        simp only [ε_L, fourVelOrientationCharge, hΛ0]
        have hlt : 0 < Λ 0 0 := by linarith
        simp [hlt]
      rw [h1]
      norm_num
    · have h1 : ε_L = -1 := by
        simp only [ε_L, fourVelOrientationCharge, hΛ0]
        have hlt : Λ 0 0 < 0 := by linarith
        have hnot : ¬ 0 < Λ 0 0 := not_lt.mpr hlt.le
        simp [hlt, hnot]
      rw [h1]
      norm_num
  rw [metricInner_smul, ← metricInner_pullback, heta]
  calc ε_L * ε_L * metricInner minkowskiEta3D P Q
      = ε_L ^ 2 * metricInner minkowskiEta3D P Q := by ring
    _ = metricInner minkowskiEta3D P Q := by rw [hεsq, one_mul]

end

/-! ## 定理6.5 (1+3)次元対消滅と単一光子禁止 -/
@[expose] public section

theorem pair_annihilation_inv_mass_ge_3D {m₀ κ₁ κ₂ : ℝ} {v₁ v₂ : Fin 3 → ℝ}
    (hm : 0 < m₀) (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hv₁ : v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2 = 1)
    (hv₂ : v₂ 0 ^ 2 + v₂ 1 ^ 2 + v₂ 2 ^ 2 = 1) :
    4 * m₀ ^ 2 ≤
      metricInner minkowskiEta3D (fourMomentum3D m₀ κ₁ v₁ + fourMomentum3D m₀ κ₂ v₂)
        (fourMomentum3D m₀ κ₁ v₁ + fourMomentum3D m₀ κ₂ v₂) := by
  set p₁ := fourMomentum3D m₀ κ₁ v₁
  set p₂ := fourMomentum3D m₀ κ₂ v₂
  have hnegv₁ : (-v₁) 0 ^ 2 + (-v₁) 1 ^ 2 + (-v₁) 2 ^ 2 = 1 := by
    simp only [Pi.neg_apply, neg_sq]
    exact hv₁
  set B := boost3D κ₁ (-v₁)
  have hBeta : Bᵀ * minkowskiEta3D * B = minkowskiEta3D :=
    boost3DAlg_preserves_eta (gamma_sq_sin_sq h₁) hnegv₁
  have hBp1 : B.mulVec p₁ = m₀ • restFourVel3D := by
    have hp1_eq : p₁ = m₀ • (boost3D κ₁ v₁).mulVec restFourVel3D := by
      have hrest := lorentz3D_mulVec_rest h₁ v₁
      rw [lorentz3D, Matrix.smul_mulVec] at hrest
      calc p₁ = directedMass m₀ κ₁ • fourVel3D κ₁ v₁ := rfl
        _ = (orientationCharge κ₁ * m₀) •
              (orientationCharge κ₁ • (boost3D κ₁ v₁).mulVec restFourVel3D) := by
              rw [directedMass, ← hrest]
        _ = (orientationCharge κ₁ ^ 2 * m₀) • (boost3D κ₁ v₁).mulVec restFourVel3D := by
              rw [smul_smul]
              congr 1
              ring
        _ = m₀ • (boost3D κ₁ v₁).mulVec restFourVel3D := by
              rw [orientationCharge_sq h₁, one_mul]
    have hmul_id : B * boost3D κ₁ v₁ = 1 := by
      simpa [B, boost3D, neg_neg] using boost3DAlg_mul_neg (gamma_sq_sin_sq h₁) hnegv₁
    rw [hp1_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec]
  set q := B.mulVec p₂
  have hp1_norm : metricInner minkowskiEta3D p₁ p₁ = m₀ ^ 2 :=
    dispersion_relation_3D h₁ hv₁
  have hp2_norm : metricInner minkowskiEta3D p₂ p₂ = m₀ ^ 2 :=
    dispersion_relation_3D h₂ hv₂
  have hq_norm : metricInner minkowskiEta3D q q = m₀ ^ 2 := by
    rw [← metricInner_pullback, hBeta, hp2_norm]
  have hp2_tl : 0 < metricInner minkowskiEta3D p₂ p₂ := by
    rw [hp2_norm]
    exact sq_pos_of_pos hm
  have hp2_fut : 0 < p₂ 0 := fourMomentum3D_energy_pos hm h₂ v₂
  have hq0_pos : 0 < q 0 := boost3D_preserves_future_timelike h₁ hnegv₁ hp2_tl hp2_fut
  have hm_le_q0 : m₀ ≤ q 0 := by
    rw [metricInner_minkowski3D_eq] at hq_norm
    have hsq : m₀ ^ 2 ≤ q 0 ^ 2 := by
      nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    nlinarith
  have hp12 : metricInner minkowskiEta3D p₁ p₂ = m₀ * q 0 := by
    calc metricInner minkowskiEta3D p₁ p₂
        = metricInner (Bᵀ * minkowskiEta3D * B) p₁ p₂ := by rw [hBeta]
      _ = metricInner minkowskiEta3D (B.mulVec p₁) q := metricInner_pullback B p₁ p₂
      _ = metricInner minkowskiEta3D (m₀ • restFourVel3D) q := by rw [hBp1]
      _ = m₀ * q 0 := by
            simp [metricInner_minkowski3D_eq, restFourVel3D]
  have hbilin : metricInner minkowskiEta3D (p₁ + p₂) (p₁ + p₂) =
      metricInner minkowskiEta3D p₁ p₁ + metricInner minkowskiEta3D p₂ p₂ +
        2 * metricInner minkowskiEta3D p₁ p₂ := by
    simp only [metricInner_minkowski3D_eq, Pi.add_apply]
    ring
  rw [hbilin, hp1_norm, hp2_norm, hp12]
  nlinarith

theorem pair_annihilation_forbids_single_photon_3D {m₀ κ₁ κ₂ : ℝ}
    {v₁ v₂ : Fin 3 → ℝ} {pγ : Fin 4 → ℝ}
    (hm : 0 < m₀) (h₁ : Real.cos κ₁ ≠ 0) (h₂ : Real.cos κ₂ ≠ 0)
    (hv₁ : v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2 = 1)
    (hv₂ : v₂ 0 ^ 2 + v₂ 1 ^ 2 + v₂ 2 ^ 2 = 1)
    (hγ : metricInner minkowskiEta3D pγ pγ = 0) :
    fourMomentum3D m₀ κ₁ v₁ + fourMomentum3D m₀ κ₂ v₂ ≠ pγ := by
  intro heq
  have hge := pair_annihilation_inv_mass_ge_3D hm h₁ h₂ hv₁ hv₂
  rw [heq, hγ] at hge
  nlinarith [sq_pos_of_pos hm]

end

/-! ## 定理7.2 有向電荷と Lorentz 力 -/
@[expose] public section

noncomputable def directedCharge (q₀ κ : ℝ) : ℝ :=
  orientationCharge κ * q₀

def cross3 (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

def lorentzForce3D (q : ℝ) (E v B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  q • (E + cross3 v B)

def fieldTensor (dA : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  dA μ ν - dA ν μ

theorem directedCharge_transform {q₀ κ_L κ κ₁₂ : ℝ}
    (hε : orientationCharge κ₁₂ = orientationCharge κ_L * orientationCharge κ) :
    directedCharge q₀ κ₁₂ = orientationCharge κ_L * directedCharge q₀ κ := by
  simp [directedCharge, hε, mul_assoc]

theorem charge_mass_ratio_inv {q₀ m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    directedCharge q₀ κ / directedMass m₀ κ = q₀ / m₀ := by
  have hεsq : orientationCharge κ ^ 2 = 1 := orientationCharge_sq hcos
  have hε : orientationCharge κ ≠ 0 := by
    intro h0
    rw [h0] at hεsq
    norm_num at hεsq
  simp [directedCharge, directedMass, mul_div_mul_left _ _ hε]

theorem lorentzForce3D_antimatter_opposite {q₀ κ_mat κ_anti : ℝ} (E v B : Fin 3 → ℝ)
    (hmat : 0 < Real.cos κ_mat) (hanti : Real.cos κ_anti < 0) :
    lorentzForce3D (directedCharge q₀ κ_anti) E v B =
      -(lorentzForce3D (directedCharge q₀ κ_mat) E v B) := by
  ext i
  simp only [lorentzForce3D, directedCharge, orientationCharge_of_pos hmat,
    orientationCharge_of_neg hanti, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem covariant_lorentz_force_antimatter_opposite {m₀ q₀ κ : ℝ}
    (hcos : Real.cos κ ≠ 0) (acc_std Fu_std : Fin 4 → ℝ) :
    directedMass m₀ κ • acc_std =
        directedCharge q₀ κ • (orientationCharge κ • Fu_std) ↔
      m₀ • acc_std = (orientationCharge κ * q₀) • Fu_std := by
  have hεsq : orientationCharge κ ^ 2 = 1 := orientationCharge_sq hcos
  have hε : orientationCharge κ ≠ 0 := by
    intro h0
    rw [h0] at hεsq
    norm_num at hεsq
  constructor
  · intro h
    ext μ
    have hμ := congr_fun h μ
    have hμ' : orientationCharge κ * (m₀ * acc_std μ) =
        orientationCharge κ * (orientationCharge κ * q₀ * Fu_std μ) := by
      simp only [Pi.smul_apply, smul_eq_mul, directedMass, directedCharge] at hμ
      calc orientationCharge κ * (m₀ * acc_std μ)
          = orientationCharge κ * m₀ * acc_std μ := by ring
        _ = orientationCharge κ * q₀ * (orientationCharge κ * Fu_std μ) := hμ
        _ = orientationCharge κ * (orientationCharge κ * q₀ * Fu_std μ) := by ring
    exact mul_left_cancel₀ hε hμ'
  · intro h
    ext μ
    have hμ := congr_fun h μ
    simp only [Pi.smul_apply, smul_eq_mul, directedMass, directedCharge] at hμ ⊢
    calc orientationCharge κ * m₀ * acc_std μ
        = orientationCharge κ * (m₀ * acc_std μ) := by ring
      _ = orientationCharge κ * (orientationCharge κ * q₀ * Fu_std μ) := by rw [hμ]
      _ = orientationCharge κ * q₀ * (orientationCharge κ * Fu_std μ) := by ring

end

/-! ## 定理7.3 古典的 CPT 対称性と電磁場運動量 -/
@[expose] public section

noncomputable def emStressEnergy (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  -(∑ ρ : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, minkowskiEta3D μ α * minkowskiEta3D ρ β * F α β) *
        (∑ γ : Fin 4, minkowskiEta3D ν γ * F γ ρ)) +
    (1 / 4 : ℝ) * minkowskiEta3D μ ν *
      (∑ ρ : Fin 4, ∑ σ : Fin 4,
        F ρ σ * (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiEta3D ρ α * minkowskiEta3D σ β * F α β))

theorem cpt_symmetry_classical (m q cosκ A_dot_xdot dt dx : ℝ)
    (J : Fin 4 → ℝ) (dA : Fin 4 → Fin 4 → ℝ)
    (dF : Fin 4 → Fin 4 → ℝ) (hmaxwell : ∀ μ, (∑ ν : Fin 4, dF ν μ) = J μ) :
    ((-dx) / (-dt) = dx / dt) ∧
      (∀ μ ν, fieldTensor (fun α β => -(-dA α β)) μ ν = fieldTensor dA μ ν) ∧
      (∀ μ, (∑ ν : Fin 4, -(dF ν μ)) = (-J) μ) ∧
      ((-m) * (-cosκ) + (-q) * (-A_dot_xdot) = m * cosκ + q * A_dot_xdot) := by
  refine ⟨neg_div_neg_eq dx dt, ?_, ?_, by ring⟩
  · intro μ ν
    simp [fieldTensor]
  · intro μ
    rw [Finset.sum_neg_distrib, hmaxwell μ]
    rfl

theorem emStressEnergy_anti_rest_inv (dA : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    emStressEnergy (fieldTensor (fun α β => -(-dA α β))) μ ν =
      emStressEnergy (fieldTensor dA) μ ν := by
  have hF : fieldTensor (fun α β => -(-dA α β)) = fieldTensor dA := by
    ext α β
    simp [fieldTensor]
  rw [hF]

theorem em_total_momentum_pseudovector_transform
    {Λ Λinv : Matrix (Fin 4) (Fin 4) ℝ} (hinv : Λinv * Λ = 1)
    (ε_L : ℝ) (T : Fin 4 → Fin 4 → ℝ) (dSigma : Fin 4 → ℝ) (μ : Fin 4) :
    (∑ ν : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, Λ μ α * Λ ν β * T α β) *
        (ε_L * ∑ γ : Fin 4, Λinv γ ν * dSigma γ)) =
      ε_L * ∑ α : Fin 4, Λ μ α * (∑ β : Fin 4, T α β * dSigma β) := by
  have hkr : ∀ γ β : Fin 4, (∑ ν : Fin 4, Λinv γ ν * Λ ν β) = if γ = β then 1 else 0 := by
    intro γ β
    simpa [Matrix.mul_apply, Matrix.one_apply] using Matrix.ext_iff.mpr hinv γ β
  have hsum_γ : ∀ β : Fin 4,
      (∑ γ : Fin 4, (∑ ν : Fin 4, Λinv γ ν * Λ ν β) * dSigma γ) = dSigma β := by
    intro β
    simp_rw [hkr]
    rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hγβ
      simp [hγβ]
    · intro hβ
      exact absurd (Finset.mem_univ β) hβ
  calc (∑ ν : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4, Λ μ α * Λ ν β * T α β) *
          (ε_L * ∑ γ : Fin 4, Λinv γ ν * dSigma γ))
      = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          ε_L * (Λ μ α * (T α β * (Λinv γ ν * Λ ν β * dSigma γ))) := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => by ring
    _ = ∑ α : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          ε_L * (Λ μ α * (T α β * (Λinv γ ν * Λ ν β * dSigma γ))) := Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ ν : Fin 4,
          ε_L * (Λ μ α * (T α β * (Λinv γ ν * Λ ν β * dSigma γ))) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ε_L * ∑ α : Fin 4, Λ μ α * (∑ β : Fin 4, T α β * dSigma β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [← hsum_γ β, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

end

/-! ## 定義8.1 共変向き荷とベクトル場非依存性 -/
@[expose] public section

noncomputable def covariantOrientationCharge
    (g : Matrix (Fin 4) (Fin 4) ℝ) (V u : Fin 4 → ℝ) : ℝ :=
  if 0 < metricInner g V u then 1 else if metricInner g V u < 0 then -1 else 0

theorem covariantOrientationCharge_flat_eq_fourVel (u : Fin 4 → ℝ) :
    covariantOrientationCharge minkowskiEta3D restFourVel3D u =
      fourVelOrientationCharge u := by
  simp [covariantOrientationCharge, fourVelOrientationCharge,
    metricInner_minkowski3D_eq, restFourVel3D]

theorem covariantOrientationCharge_flat_eq (κ : ℝ) (v : Fin 3 → ℝ) :
    covariantOrientationCharge minkowskiEta3D restFourVel3D (fourVel3D κ v) =
      orientationCharge κ := by
  rw [covariantOrientationCharge_flat_eq_fourVel, fourVelOrientationCharge_fourVel3D]

theorem covariantOrientationCharge_indep {V₁ V₂ u : Fin 4 → ℝ}
    (h1_tl : 0 < metricInner minkowskiEta3D V₁ V₁) (h1_fut : 0 < V₁ 0)
    (h2_tl : 0 < metricInner minkowskiEta3D V₂ V₂) (h2_fut : 0 < V₂ 0)
    (hu : metricInner minkowskiEta3D u u = 1) :
    covariantOrientationCharge minkowskiEta3D V₁ u =
      covariantOrientationCharge minkowskiEta3D V₂ u := by
  have hu_pos : 0 < metricInner minkowskiEta3D u u := by linarith
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [metricInner_minkowski3D_eq, h0] at hu
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  rcases lt_or_gt_of_ne hu0_ne with hu_neg | hu_pos0
  · have hneg_tl : 0 < metricInner minkowskiEta3D (-u) (-u) := by
      rw [metricInner_minkowski3D_eq] at hu_pos ⊢
      simpa using hu_pos
    have hneg_fut : 0 < (-u) 0 := by
      change 0 < -u 0
      linarith
    have h1 : metricInner minkowskiEta3D V₁ u < 0 := by
      have hp := future_timelike_inner_pos h1_tl h1_fut hneg_tl hneg_fut
      rw [metricInner_minkowski3D_eq] at hp ⊢
      simp only [Pi.neg_apply] at hp
      linarith
    have h2 : metricInner minkowskiEta3D V₂ u < 0 := by
      have hp := future_timelike_inner_pos h2_tl h2_fut hneg_tl hneg_fut
      rw [metricInner_minkowski3D_eq] at hp ⊢
      simp only [Pi.neg_apply] at hp
      linarith
    have h1' : ¬ 0 < metricInner minkowskiEta3D V₁ u := not_lt.mpr h1.le
    have h2' : ¬ 0 < metricInner minkowskiEta3D V₂ u := not_lt.mpr h2.le
    simp [covariantOrientationCharge, h1, h1', h2, h2']
  · have h1 : 0 < metricInner minkowskiEta3D V₁ u :=
      future_timelike_inner_pos h1_tl h1_fut hu_pos hu_pos0
    have h2 : 0 < metricInner minkowskiEta3D V₂ u :=
      future_timelike_inner_pos h2_tl h2_fut hu_pos hu_pos0
    simp [covariantOrientationCharge, h1, h2]

end

/-! ## 定義8.1 時間向き付け反転と一般計量への拡張 -/
@[expose] public section

lemma metricInner_neg_left (g : Matrix (Fin 4) (Fin 4) ℝ) (V u : Fin 4 → ℝ) :
    metricInner g (-V) u = -metricInner g V u := by
  simp only [metricInner, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => by ring

theorem covariantOrientationCharge_neg_time_orientation
    (g : Matrix (Fin 4) (Fin 4) ℝ) (V u : Fin 4 → ℝ) :
    covariantOrientationCharge g (-V) u = -covariantOrientationCharge g V u := by
  simp only [covariantOrientationCharge, metricInner_neg_left]
  rcases lt_trichotomy (metricInner g V u) 0 with hneg | hzero | hpos
  · have h1 : ¬ 0 < metricInner g V u := by linarith
    have h2 : 0 < -metricInner g V u := by linarith
    simp [hneg, h1, h2]
  · simp [hzero]
  · have h2 : -metricInner g V u < 0 := by linarith
    have h3 : ¬ 0 < -metricInner g V u := by linarith
    simp [hpos, h2, h3]

theorem covariantOrientationCharge_indep_general {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) {V₁ V₂ u : Fin 4 → ℝ}
    (h1_tl : 0 < metricInner g V₁ V₁) (h1_fut : 0 < (P.mulVec V₁) 0)
    (h2_tl : 0 < metricInner g V₂ V₂) (h2_fut : 0 < (P.mulVec V₂) 0)
    (hu : metricInner g u u = 1) :
    covariantOrientationCharge g V₁ u = covariantOrientationCharge g V₂ u := by
  subst hg
  have h1_tl' : 0 < metricInner minkowskiEta3D (P.mulVec V₁) (P.mulVec V₁) := by
    rwa [metricInner_pullback] at h1_tl
  have h2_tl' : 0 < metricInner minkowskiEta3D (P.mulVec V₂) (P.mulVec V₂) := by
    rwa [metricInner_pullback] at h2_tl
  have hu' : metricInner minkowskiEta3D (P.mulVec u) (P.mulVec u) = 1 := by
    rwa [metricInner_pullback] at hu
  have hflat := covariantOrientationCharge_indep h1_tl' h1_fut h2_tl' h2_fut hu'
  simpa only [covariantOrientationCharge, metricInner_pullback] using hflat

end

/-! ## 定理8.2 曲がった時空の共変エネルギー密度正定値性 -/
@[expose] public section

def stressEnergyDensityKernel (g : Matrix (Fin 4) (Fin 4) ℝ)
    (m₀ ε dsNorm : ℝ) (V u : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    ((ε * m₀) * u μ * u ν * (ε * dsNorm)) * g.mulVec V μ * g.mulVec V ν

lemma metric_symm_of_pullback {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) (μ ν : Fin 4) :
    g μ ν = g ν μ := by
  subst hg
  have hη : minkowskiEta3Dᵀ = minkowskiEta3D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minkowskiEta3D]
  have hT : (Pᵀ * minkowskiEta3D * P)ᵀ = Pᵀ * minkowskiEta3D * P := by
    simp [Matrix.transpose_mul, hη, Matrix.mul_assoc]
  simpa [Matrix.transpose_apply] using Matrix.ext_iff.mpr hT ν μ

lemma sum_mulVec_eq_metricInner {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) (V u : Fin 4 → ℝ) :
    (∑ μ : Fin 4, u μ * g.mulVec V μ) = metricInner g V u := by
  calc (∑ μ : Fin 4, u μ * g.mulVec V μ)
      = ∑ μ : Fin 4, ∑ α : Fin 4, g α μ * V α * u μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [metric_symm_of_pullback hg μ α]
          ring
    _ = ∑ α : Fin 4, ∑ μ : Fin 4, g α μ * V α * u μ := Finset.sum_comm
    _ = metricInner g V u := rfl

lemma timelike_inner_ne_zero_flat {V u : Fin 4 → ℝ}
    (hV_tl : 0 < metricInner minkowskiEta3D V V) (hV_fut : 0 < V 0)
    (hu : metricInner minkowskiEta3D u u = 1) :
    metricInner minkowskiEta3D V u ≠ 0 := by
  have hu_pos : 0 < metricInner minkowskiEta3D u u := by linarith
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [metricInner_minkowski3D_eq, h0] at hu
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  rcases lt_or_gt_of_ne hu0_ne with hu_neg | hu_pos0
  · have hneg_tl : 0 < metricInner minkowskiEta3D (-u) (-u) := by
      rw [metricInner_minkowski3D_eq] at hu_pos ⊢
      simpa using hu_pos
    have hneg_fut : 0 < (-u) 0 := by
      change 0 < -u 0
      linarith
    have hp := future_timelike_inner_pos hV_tl hV_fut hneg_tl hneg_fut
    have hlt : metricInner minkowskiEta3D V u < 0 := by
      rw [metricInner_minkowski3D_eq] at hp ⊢
      simp only [Pi.neg_apply] at hp
      linarith
    exact hlt.ne
  · exact (future_timelike_inner_pos hV_tl hV_fut hu_pos hu_pos0).ne'

lemma covariantOrientationCharge_sq {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) {V u : Fin 4 → ℝ}
    (hV_tl : 0 < metricInner g V V) (hV_fut : 0 < (P.mulVec V) 0)
    (hu : metricInner g u u = 1) :
    metricInner g V u ≠ 0 ∧ covariantOrientationCharge g V u ^ 2 = 1 := by
  subst hg
  have hV_tl' : 0 < metricInner minkowskiEta3D (P.mulVec V) (P.mulVec V) := by
    rwa [metricInner_pullback] at hV_tl
  have hu' : metricInner minkowskiEta3D (P.mulVec u) (P.mulVec u) = 1 := by
    rwa [metricInner_pullback] at hu
  have hne' : metricInner minkowskiEta3D (P.mulVec V) (P.mulVec u) ≠ 0 :=
    timelike_inner_ne_zero_flat hV_tl' hV_fut hu'
  have hne : metricInner (Pᵀ * minkowskiEta3D * P) V u ≠ 0 := by
    rwa [metricInner_pullback]
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hε : covariantOrientationCharge (Pᵀ * minkowskiEta3D * P) V u = -1 := by
      have hnot : ¬ 0 < metricInner (Pᵀ * minkowskiEta3D * P) V u := not_lt.mpr hneg.le
      simp [covariantOrientationCharge, hneg, hnot]
    rw [hε]
    norm_num
  · have hε : covariantOrientationCharge (Pᵀ * minkowskiEta3D * P) V u = 1 := by
      simp [covariantOrientationCharge, hpos]
    rw [hε]
    norm_num

theorem curved_energy_density_pos {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) {V u : Fin 4 → ℝ}
    (hV_tl : 0 < metricInner g V V) (hV_fut : 0 < (P.mulVec V) 0)
    (hu : metricInner g u u = 1) {m₀ dsNorm : ℝ} (hm : 0 < m₀) (hds : 0 < dsNorm) :
    stressEnergyDensityKernel g m₀ (covariantOrientationCharge g V u) dsNorm V u =
        m₀ * (metricInner g V u) ^ 2 * dsNorm ∧
      0 < stressEnergyDensityKernel g m₀ (covariantOrientationCharge g V u) dsNorm V u := by
  obtain ⟨hne, hεsq⟩ := covariantOrientationCharge_sq hg hV_tl hV_fut hu
  set ε := covariantOrientationCharge g V u
  have hsum : (∑ μ : Fin 4, u μ * g.mulVec V μ) = metricInner g V u :=
    sum_mulVec_eq_metricInner hg V u
  have heq :
      stressEnergyDensityKernel g m₀ ε dsNorm V u =
        m₀ * (metricInner g V u) ^ 2 * dsNorm := by
    calc stressEnergyDensityKernel g m₀ ε dsNorm V u
        = ∑ μ : Fin 4, ∑ ν : Fin 4,
            (ε ^ 2 * m₀ * dsNorm) * ((u μ * g.mulVec V μ) * (u ν * g.mulVec V ν)) := by
              simp only [stressEnergyDensityKernel]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ μ : Fin 4, (ε ^ 2 * m₀ * dsNorm) *
            ((u μ * g.mulVec V μ) * ∑ ν : Fin 4, u ν * g.mulVec V ν) := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (ε ^ 2 * m₀ * dsNorm) *
            ∑ μ : Fin 4, (u μ * g.mulVec V μ) * ∑ ν : Fin 4, u ν * g.mulVec V ν := by
              rw [← Finset.mul_sum]
      _ = (ε ^ 2 * m₀ * dsNorm) *
            ((∑ μ : Fin 4, u μ * g.mulVec V μ) * ∑ ν : Fin 4, u ν * g.mulVec V ν) := by
              rw [Finset.sum_mul]
      _ = m₀ * (metricInner g V u) ^ 2 * dsNorm := by
              rw [hεsq, hsum]
              ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos (mul_pos hm (sq_pos_of_ne_zero hne)) hds

end

/-! ## 定理8.2・系8.3 エネルギー運動量テンソル・重力源・暴走運動の非存在 -/
@[expose] public section

def geodesicLHS (a : Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  a μ + ∑ ν : Fin 4, ∑ ρ : Fin 4, Γ μ ν ρ * u ν * u ρ

noncomputable def antiAccKappa (a s : ℝ) : ℝ :=
  kappaOfRapidity (-1) (-a * s)

theorem cos_antiAccKappa (a s : ℝ) :
    Real.cos (antiAccKappa a s) = -1 / Real.cosh (a * s) := by
  rw [antiAccKappa, cos_kappaOfRapidity (Or.inr rfl) (-a * s), neg_mul, Real.cosh_neg]

theorem hilbert_stress_kernel_eq {m₀ ε dsNorm : ℝ} (hε : ε ^ 2 = 1) (hds : dsNorm ≠ 0)
    (u : Fin 4 → ℝ) (μ ν : Fin 4) :
    m₀ * (u μ * (ε * dsNorm)) * (u ν * (ε * dsNorm)) / dsNorm =
        m₀ * u μ * u ν * dsNorm ∧
      (ε * m₀) * u μ * u ν * (ε * dsNorm) = m₀ * u μ * u ν * dsNorm := by
  constructor
  · rw [div_eq_iff hds]
    calc m₀ * (u μ * (ε * dsNorm)) * (u ν * (ε * dsNorm))
        = ε ^ 2 * (m₀ * u μ * u ν * dsNorm * dsNorm) := by ring
      _ = m₀ * u μ * u ν * dsNorm * dsNorm := by rw [hε, one_mul]
  · calc (ε * m₀) * u μ * u ν * (ε * dsNorm)
        = ε ^ 2 * (m₀ * u μ * u ν * dsNorm) := by ring
      _ = m₀ * u μ * u ν * dsNorm := by rw [hε, one_mul]

theorem flat_stress_energy_components {m₀ κ : ℝ} (hcos : Real.cos κ ≠ 0) :
    directedMass m₀ κ * (1 / Real.cos κ) ^ 2 * Real.cos κ = energy1D m₀ κ ∧
      directedMass m₀ κ * (1 / Real.cos κ) * (Real.sin κ / Real.cos κ) * Real.cos κ =
        momentum1D m₀ κ ∧
      directedMass m₀ κ * (Real.sin κ / Real.cos κ) ^ 2 * Real.cos κ =
        momentum1D m₀ κ * Real.sin κ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [energy1D]
    field_simp [hcos]
  · simp [momentum1D, energy1D]
    field_simp [hcos]
  · simp [momentum1D, energy1D]
    field_simp [hcos]

theorem flat_Ttt_pos {m₀ κ : ℝ} (hm : 0 < m₀) (hcos : Real.cos κ ≠ 0) :
    0 < directedMass m₀ κ * (1 / Real.cos κ) ^ 2 * Real.cos κ := by
  rw [(flat_stress_energy_components hcos).1]
  exact energy1D_pos hm hcos

theorem geodesic_proper_time_reversal_inv (a : Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ) (μ : Fin 4) :
    geodesicLHS (((-1 : ℝ) ^ 2) • a) Γ ((-1 : ℝ) • u) μ = geodesicLHS a Γ u μ := by
  simp only [geodesicLHS, Pi.smul_apply, smul_eq_mul]
  have h1 : (-1 : ℝ) ^ 2 * a μ = a μ := by ring
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  ring

theorem no_bondi_runaway {g P : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = Pᵀ * minkowskiEta3D * P) {V u : Fin 4 → ℝ}
    (hV_tl : 0 < metricInner g V V) (hV_fut : 0 < (P.mulVec V) 0)
    (hu : metricInner g u u = 1) {m₀ a dsNorm : ℝ}
    (hm : 0 < m₀) (ha : 0 < a) (hds : 0 < dsNorm) (s : ℝ)
    (acc : Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    Real.cos (antiAccKappa a s) < 0 ∧
      (0 < energy1D m₀ (antiAccKappa a s) ∧
        0 < Real.cos (antiAccKappa a s) * antiAccFourForce m₀ a s 1) ∧
      (0 < stressEnergyDensityKernel g m₀ (covariantOrientationCharge g V u) dsNorm V u ∧
        0 < directedMass m₀ (antiAccKappa a s) *
          (1 / Real.cos (antiAccKappa a s)) ^ 2 * Real.cos (antiAccKappa a s)) ∧
      (∀ μ, geodesicLHS (((-1 : ℝ) ^ 2) • acc) Γ ((-1 : ℝ) • u) μ =
        geodesicLHS acc Γ u μ) := by
  have hcos_eq : Real.cos (antiAccKappa a s) = -1 / Real.cosh (a * s) :=
    cos_antiAccKappa a s
  have hanti : Real.cos (antiAccKappa a s) < 0 := by
    rw [hcos_eq]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.cosh_pos (a * s))
  have hcos : Real.cos (antiAccKappa a s) ≠ 0 := hanti.ne
  refine ⟨hanti, ⟨energy1D_pos hm hcos, ?_⟩,
    ⟨(curved_energy_density_pos hg hV_tl hV_fut hu hm hds).2, flat_Ttt_pos hm hcos⟩,
    geodesic_proper_time_reversal_inv acc Γ u⟩
  rw [hcos_eq, antiAccThreeForce_const]
  exact mul_pos hm ha

end

/-! ## 定理9.2 有向保存荷と反応選択則 -/
@[expose] public section

noncomputable def directedConservedCharge {N : ℕ} (Q₀ : Fin N → ℝ) (κ : ℝ) (I : Fin N) : ℝ :=
  orientationCharge κ * Q₀ I

theorem directedConservedCharge_transform {N : ℕ} (Q₀ : Fin N → ℝ) {κ_L κ κ₁₂ : ℝ}
    (hε : orientationCharge κ₁₂ = orientationCharge κ_L * orientationCharge κ) (I : Fin N) :
    directedConservedCharge Q₀ κ₁₂ I =
      orientationCharge κ_L * directedConservedCharge Q₀ κ I := by
  simp [directedConservedCharge, hε, mul_assoc]

theorem directedConservedCharge_photon {N : ℕ} (Q₀ : Fin N → ℝ) {κ : ℝ}
    (hlight : Real.cos κ = 0) (I : Fin N) :
    directedConservedCharge Q₀ κ I = 0 := by
  simp [directedConservedCharge, orientationCharge, hlight]

theorem directedConservedCharge_anti_rest {N : ℕ} (Q₀ : Fin N → ℝ) (κ : ℝ) (I : Fin N) :
    orientationCharge Real.pi * directedConservedCharge Q₀ κ I =
      -directedConservedCharge Q₀ κ I := by
  rw [orientationCharge_pi]
  ring

theorem same_species_pair_annihilation_allowed {N : ℕ} (Q₀ : Fin N → ℝ) {κ₁ κ₂ : ℝ}
    (h1 : 0 < Real.cos κ₁) (h2 : Real.cos κ₂ < 0) :
    orientationCharge κ₁ + orientationCharge κ₂ = 0 ∧
      ∀ I : Fin N, directedConservedCharge Q₀ κ₁ I + directedConservedCharge Q₀ κ₂ I = 0 := by
  refine ⟨?_, ?_⟩
  · rw [orientationCharge_of_pos h1, orientationCharge_of_neg h2]
    ring
  · intro I
    simp [directedConservedCharge, orientationCharge_of_pos h1, orientationCharge_of_neg h2]

theorem different_species_pair_annihilation_forbidden {N : ℕ} (Q₀₁ Q₀₂ : Fin N → ℝ) {κ₁ κ₂ : ℝ}
    (h1 : 0 < Real.cos κ₁) (h2 : Real.cos κ₂ < 0) (hdiff : ∃ I : Fin N, Q₀₁ I ≠ Q₀₂ I) :
    ∃ I : Fin N, directedConservedCharge Q₀₁ κ₁ I + directedConservedCharge Q₀₂ κ₂ I ≠ 0 := by
  rcases hdiff with ⟨I, hI⟩
  refine ⟨I, ?_⟩
  simp only [directedConservedCharge, orientationCharge_of_pos h1, orientationCharge_of_neg h2]
  intro hzero
  apply hI
  linarith

theorem same_sign_pair_annihilation_forbidden {N : ℕ} (Q₀₁ Q₀₂ : Fin N → ℝ) {κ₁ κ₂ : ℝ}
    (h1 : Real.cos κ₁ ≠ 0) (hsame : orientationCharge κ₁ = orientationCharge κ₂)
    (hnonzero : ∃ I : Fin N, Q₀₁ I ≠ 0)
    (hunique : Q₀₁ ≠ Q₀₂ → ∃ I : Fin N, Q₀₁ I ≠ -Q₀₂ I) :
    ∃ I : Fin N, directedConservedCharge Q₀₁ κ₁ I + directedConservedCharge Q₀₂ κ₂ I ≠ 0 := by
  have hεsq : orientationCharge κ₁ ^ 2 = 1 := orientationCharge_sq h1
  have hεne : orientationCharge κ₁ ≠ 0 := by
    intro h0
    rw [h0] at hεsq
    norm_num at hεsq
  by_cases hspec : Q₀₁ = Q₀₂
  · subst hspec
    rcases hnonzero with ⟨I, hI⟩
    refine ⟨I, ?_⟩
    simp only [directedConservedCharge, ← hsame]
    intro hzero
    have h2 : orientationCharge κ₁ * (2 * Q₀₁ I) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hε0 | hq0
    · exact hεne hε0
    · exact hI (by linarith)
  · rcases hunique hspec with ⟨I, hI⟩
    refine ⟨I, ?_⟩
    simp only [directedConservedCharge, ← hsame]
    intro hzero
    have hsum : orientationCharge κ₁ * (Q₀₁ I + Q₀₂ I) = 0 := by linarith
    rcases mul_eq_zero.mp hsum with hε0 | hq0
    · exact hεne hε0
    · exact hI (by linarith)

theorem pair_annihilation_necessary_condition {N : ℕ} (Q₀₁ Q₀₂ : Fin N → ℝ) {κ₁ κ₂ : ℝ}
    (h1 : Real.cos κ₁ ≠ 0) (h2 : Real.cos κ₂ ≠ 0)
    (hnonzero : ∃ I : Fin N, Q₀₁ I ≠ 0)
    (hunique : Q₀₁ ≠ Q₀₂ → ∃ I : Fin N, Q₀₁ I ≠ -Q₀₂ I)
    (hcons : ∀ I : Fin N,
      directedConservedCharge Q₀₁ κ₁ I + directedConservedCharge Q₀₂ κ₂ I = 0) :
    orientationCharge κ₁ = -orientationCharge κ₂ ∧ Q₀₁ = Q₀₂ := by
  have hε1 : orientationCharge κ₁ = 1 ∨ orientationCharge κ₁ = -1 := by
    rcases lt_or_gt_of_ne h1 with hneg | hpos
    · exact Or.inr (orientationCharge_of_neg hneg)
    · exact Or.inl (orientationCharge_of_pos hpos)
  have hε2 : orientationCharge κ₂ = 1 ∨ orientationCharge κ₂ = -1 := by
    rcases lt_or_gt_of_ne h2 with hneg | hpos
    · exact Or.inr (orientationCharge_of_neg hneg)
    · exact Or.inl (orientationCharge_of_pos hpos)
  have hopp : orientationCharge κ₁ = -orientationCharge κ₂ := by
    rcases hε1 with h1' | h1' <;> rcases hε2 with h2' | h2'
    · exfalso
      have hsame : orientationCharge κ₁ = orientationCharge κ₂ := by rw [h1', h2']
      rcases same_sign_pair_annihilation_forbidden Q₀₁ Q₀₂ h1 hsame hnonzero hunique with
        ⟨I, hI⟩
      exact hI (hcons I)
    · rw [h1', h2']
      norm_num
    · rw [h1', h2']
    · exfalso
      have hsame : orientationCharge κ₁ = orientationCharge κ₂ := by rw [h1', h2']
      rcases same_sign_pair_annihilation_forbidden Q₀₁ Q₀₂ h1 hsame hnonzero hunique with
        ⟨I, hI⟩
      exact hI (hcons I)
  refine ⟨hopp, ?_⟩
  ext I
  have hI : (-orientationCharge κ₂) * Q₀₁ I + orientationCharge κ₂ * Q₀₂ I = 0 := by
    simpa [directedConservedCharge, hopp] using hcons I
  rcases hε2 with h2' | h2'
  · rw [h2'] at hI
    linarith
  · rw [h2'] at hI
    linarith

end

/-! ## 定理9.2 反応選択則の具体例 -/
@[expose] public section

def electronQ₀ (e : ℝ) : Fin 4 → ℝ := ![-e, 0, 1, 0]
def muonQ₀ (e : ℝ) : Fin 4 → ℝ := ![-e, 0, 0, 1]
def protonQ₀ (e : ℝ) : Fin 4 → ℝ := ![e, 1, 0, 0]
def neutronQ₀ : Fin 4 → ℝ := ![0, 1, 0, 0]

theorem proton_electron_annihilation_forbidden (e : ℝ) {κ_p κ_e : ℝ}
    (hp : 0 < Real.cos κ_p) (he : 0 < Real.cos κ_e) :
    directedConservedCharge (protonQ₀ e) κ_p 0 +
        directedConservedCharge (electronQ₀ e) κ_e 0 = 0 ∧
      ¬ ∀ I : Fin 4,
        directedConservedCharge (protonQ₀ e) κ_p I +
          directedConservedCharge (electronQ₀ e) κ_e I = 0 := by
  constructor
  · simp [directedConservedCharge, protonQ₀, electronQ₀,
      orientationCharge_of_pos hp, orientationCharge_of_pos he]
  · intro hall
    have hB := hall 1
    simp [directedConservedCharge, protonQ₀, electronQ₀,
      orientationCharge_of_pos hp, orientationCharge_of_pos he] at hB

theorem proton_antineutron_annihilation_forbidden {e κ_p κ_nbar : ℝ}
    (he : 0 < e) (hp : 0 < Real.cos κ_p) (hn : Real.cos κ_nbar < 0) :
    orientationCharge κ_p + orientationCharge κ_nbar = 0 ∧
      directedConservedCharge (protonQ₀ e) κ_p 1 +
        directedConservedCharge neutronQ₀ κ_nbar 1 = 0 ∧
      ¬ ∀ I : Fin 4,
        directedConservedCharge (protonQ₀ e) κ_p I +
          directedConservedCharge neutronQ₀ κ_nbar I = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orientationCharge_of_pos hp, orientationCharge_of_neg hn]
    ring
  · simp [directedConservedCharge, protonQ₀, neutronQ₀,
      orientationCharge_of_pos hp, orientationCharge_of_neg hn]
  · intro hall
    have hq := hall 0
    simp [directedConservedCharge, protonQ₀, neutronQ₀,
      orientationCharge_of_pos hp, orientationCharge_of_neg hn] at hq
    linarith

theorem electron_antimuon_annihilation_forbidden (e : ℝ) {κ_e κ_mubar : ℝ}
    (he : 0 < Real.cos κ_e) (hm : Real.cos κ_mubar < 0) :
    orientationCharge κ_e + orientationCharge κ_mubar = 0 ∧
      directedConservedCharge (electronQ₀ e) κ_e 0 +
        directedConservedCharge (muonQ₀ e) κ_mubar 0 = 0 ∧
      ¬ ∀ I : Fin 4,
        directedConservedCharge (electronQ₀ e) κ_e I +
          directedConservedCharge (muonQ₀ e) κ_mubar I = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orientationCharge_of_pos he, orientationCharge_of_neg hm]
    ring
  · simp [directedConservedCharge, electronQ₀, muonQ₀,
      orientationCharge_of_pos he, orientationCharge_of_neg hm]
  · intro hall
    have hLe := hall 2
    simp [directedConservedCharge, electronQ₀, muonQ₀,
      orientationCharge_of_pos he, orientationCharge_of_neg hm] at hLe

end
