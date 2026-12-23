module

public import ThermalCrystals.Ground.TwoHoleDomainLinear

/-! # Polarization of the shifted two-hole sector form -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting
variable {S : Lattice} {n : ℕ}

/-- The complex spectator kinetic and potential pairing. -/
def columnFormPair (V : TwoColumnIndex n → ℝ) (C : ℝ) (u v : ColumnSpace' S n) : ℂ :=
  twoHoleKineticPair u v + ∫ p, (V p : ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n + C*inner ℂ u v

theorem columnPair_integrable (V : TwoColumnIndex n → ℝ) (hV : Measurable V) (u v : ColumnSpace' S n)
    (hu : Integrable (fun p => V p*‖u p‖^2) (twoTagColumnMeasure S n))
    (hv : Integrable (fun p => V p*‖v p‖^2) (twoTagColumnMeasure S n)) :
    Integrable (fun p => (V p : ℂ)*(conj (u p)*v p)) (twoTagColumnMeasure S n) := by
  apply (hu.abs.add hv.abs).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable u).star.mul (Lp.aestronglyMeasurable v)))
  filter_upwards with p
  change ‖(V p : ℂ)*(conj (u p)*v p)‖ ≤ |V p*‖u p‖^2|+|V p*‖v p‖^2|
  simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_sq]
  nlinarith [mul_nonneg (abs_nonneg (V p)) (sq_nonneg (‖u p‖-‖v p‖)),
    mul_nonneg (abs_nonneg (V p)) (sq_nonneg ‖u p‖), mul_nonneg (abs_nonneg (V p)) (sq_nonneg ‖v p‖)]

theorem columnForm_conj (V : TwoColumnIndex n → ℝ) (C : ℝ) (u v : ColumnSpace' S n) :
    conj (columnFormPair V C u v) = columnFormPair V C v u := by
  simp only [columnFormPair,map_add,twoHoleKineticPair_conj, map_mul,Complex.conj_ofReal, inner_conj_symm,← integral_conj]
  congr 2
  apply integral_congr_ae
  filter_upwards with p
  simp only [Complex.conj_conj]
  ring

private theorem columnForm_smul (V : TwoColumnIndex n → ℝ) (C : ℝ) (u v : ColumnSpace' S n) (a : ℂ) :
    columnFormPair V C u (a • v) = a*columnFormPair V C u v := by
  have eq : (fun p => (V p : ℂ)*(conj (u p)*(a • v) p)) =ᵐ[twoTagColumnMeasure S n]
      fun p => a*((V p : ℂ)*(conj (u p)*v p)) := by
    filter_upwards [Lp.coeFn_smul a v] with p he
    rw [he,Pi.smul_apply,smul_eq_mul];ring
  simp only [columnFormPair,twoHoleKineticPair_smul_right,integral_congr_ae eq,integral_const_mul,inner_smul_right]
  ring

theorem columnForm_add {c R : Cell} {δ : ℝ} (V : TwoColumnIndex n → ℝ) (hV : Measurable V) (C : ℝ)
    (hi : ∀ v : ColumnSpace' S n, TwoHoleFormDomain c R δ v → Integrable (fun p => V p*‖v p‖^2) (twoTagColumnMeasure S n))
    {u v w : ColumnSpace' S n} (hu : TwoHoleFormDomain c R δ u)
    (hv : TwoHoleFormDomain c R δ v) (hw : TwoHoleFormDomain c R δ w) :
    columnFormPair V C u (v+w) = columnFormPair V C u v + columnFormPair V C u w := by
  have eq : (fun p => (V p : ℂ)*(conj (u p)*(v+w) p)) =ᵐ[twoTagColumnMeasure S n]
      fun p => (V p : ℂ)*(conj (u p)*v p)+(V p : ℂ)*(conj (u p)*w p) := by
    filter_upwards [Lp.coeFn_add v w] with p e
    rw [e,Pi.add_apply];ring
  rw [columnFormPair,columnFormPair,columnFormPair,twoHoleKineticPair_add_right hu hv hw,
    integral_congr_ae eq,integral_add (columnPair_integrable V hV _ _ (hi u hu) (hi v hv))
       (columnPair_integrable V hV _ _ (hi u hu) (hi w hw)),inner_add_right]
  ring

private theorem columnForm_square {c R : Cell} {δ : ℝ} (V : TwoColumnIndex n → ℝ) (hV : Measurable V) (C : ℝ)
    (hi : ∀ v : ColumnSpace' S n, TwoHoleFormDomain c R δ v → Integrable (fun p => V p*‖v p‖^2) (twoTagColumnMeasure S n))
    {u v : ColumnSpace' S n} (hu : TwoHoleFormDomain c R δ u) (hv : TwoHoleFormDomain c R δ v) (a : ℂ) :
    let B := columnFormPair V C (S := S)
    (B (u+a • v) (u+a • v)).re = (B u u).re + ‖a‖^2*(B v v).re +2*(a*B u v).re := by
  let B := columnFormPair V C (S := S)
  let w := u+a • v
  have hw := hu.add (hv.smul a)
  have rule (s : ColumnSpace' S n) (hs : TwoHoleFormDomain c R δ s) : B s w = B s u+a*B s v := by
    change columnFormPair V C s (u+a • v) = _
    rw [columnForm_add V hV C hi hs hu (hv.smul a),columnForm_smul]
  have ew : B w w = B u u + conj (a*B u v) + a*B u v +(‖a‖^2:ℝ)*B v v := by
    have ex₁ : B w u = conj (B u w) := (columnForm_conj V C u w).symm
    have ex₂ : B w v = conj (B v w) := (columnForm_conj V C v w).symm
    rw [rule w hw,ex₁,ex₂,rule u hu,rule v hv,map_add,map_add,map_mul,map_mul]
    change _ = B u u+conj a*conj (B u v)+a*B u v+_*B v v
    rw [show conj (B u u) = B u u from columnForm_conj ..,show conj (B v v)=B v v from columnForm_conj ..,
      show conj (B v u) = B u v from columnForm_conj ..]
    rw [show ((‖a‖^2:ℝ):ℂ) = a*conj a by rw [mul_comm,Complex.conj_mul'];norm_cast]
    ring
  change (B w w).re = _
  rw [ew]
  simp only [Complex.add_re,Complex.conj_re,Complex.re_ofReal_mul]
  ring

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl

/-- The complex Hermitian form paired with its positive mass shift. -/
def twoHoleShiftedFormPair {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (x y : Phys) (u v : ColumnSpace' L n) : ℂ :=
  E.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y u v + C*inner ℂ u v

theorem twoHoleShiftedFormPair_self {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (x y : Phys) (v : ColumnSpace' L n) :
    (E.twoHoleShiftedFormPair hN g c R C x y v v).re =
      E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y v + C*‖v‖^2 := by
  rw [twoHoleShiftedFormPair,Complex.add_re,E.re_twoHoleRegularFormPair,Complex.re_ofReal_mul,show (inner ℂ v v).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) v]

theorem twoHoleShiftedFormPair_smul {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (x y : Phys) (u v : ColumnSpace' L n) (a b : ℂ) :
    E.twoHoleShiftedFormPair hN g c R C x y (a • u) (b • v) = conj a*b*E.twoHoleShiftedFormPair hN g c R C x y u v := by
  let V (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2
  change columnFormPair V C (a • u) (b • v) = _*columnFormPair V C u v
  rw [columnForm_smul,← columnForm_conj V C v (a • u),columnForm_smul,map_mul,columnForm_conj]
  ring

theorem twoHoleShiftedForm_smul {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative L E.cell.green)
    (c R : Cell) (C : ℝ) (x y : Phys) (u : ColumnSpace' L n) (a : ℂ) :
    let Q (v : ColumnSpace' L n) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c)
      (twoHoleSiteCharge M l hl R) x y v+C*‖v‖^2
    Q (a • u) = ‖a‖^2 * Q u := by
  have h := congrArg Complex.re (E.twoHoleShiftedFormPair_smul hN g c R C x y u u a a)
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,twoHoleShiftedFormPair_self,twoHoleShiftedFormPair_self] at h
  exact h

/-- The four diagonal values determine the complex matrix element and their
sum cancels both cross terms. This also holds with zero mass in either input vector. -/
theorem twoHoleShiftedFormPair_polarization {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative L E.cell.green) (c R : Cell) (C δ : ℝ) (x y : Phys)
    (hi : ∀ w : ColumnSpace' L n, TwoHoleFormDomain c R δ w → Integrable (fun p : TwoColumnIndex n => E.twoHoleRegularPotential hN g c R
      (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2 * ‖w p‖^2) (twoTagColumnMeasure L n))
    {u v : ColumnSpace' L n} (hu : TwoHoleFormDomain c R δ u) (hv : TwoHoleFormDomain c R δ v) :
    let Q (w : ColumnSpace' L n) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y w + C*‖w‖^2
    let H (a : ℂ) := Q (u+a • v)
    E.twoHoleShiftedFormPair hN g c R C x y u v =
      ((H 1-H (-1) : ℝ) : ℂ)/4 - Complex.I*((H Complex.I-H (-Complex.I) : ℝ) : ℂ)/4 ∧
      H 1+H (-1)+H Complex.I+H (-Complex.I) = 4*(Q u+Q v) := by
  let V (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2
  have hmG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hq := (measurable_snd.comp (measurable_snd.comp measurable_snd) : Measurable (fun p : TwoColumnIndex n => p.2.2.2))
  have hV : Measurable V := by
    have hh : Measurable (fun p : TwoColumnIndex n => twoHoleCoulombPotential M l hl hN g.value (c+greenProjection L x) (R+greenProjection L y) p.2.2.2) := (GibbsNonvacuity.coulomb_measurable M l hl hmG).comp ((twoTagJoin hN).measurable.comp (measurable_const.prodMk hq))
    exact ((hh.add_const _).add_const _).sub_const _
  let Q (w : ColumnSpace' L n) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y w + C*‖w‖^2
  let B := E.twoHoleShiftedFormPair hN g c R C x y u v
  have sqr (a : ℂ) : Q (u+a • v) = Q u+‖a‖^2*Q v+2*(a*B).re := by
    have h := columnForm_square V hV C hi hu hv a
    change (E.twoHoleShiftedFormPair hN g c R C x y (u+a • v) (u+a • v)).re =
      (E.twoHoleShiftedFormPair hN g c R C x y u u).re + ‖a‖^2*(E.twoHoleShiftedFormPair hN g c R C x y v v).re+2*(a*B).re at h
    simpa only [twoHoleShiftedFormPair_self] using h
  change B = ((Q (u+1 • v)-Q (u+(-1:ℂ) • v) : ℝ):ℂ)/4 - Complex.I*((Q (u+Complex.I • v)-Q (u+(-Complex.I) • v) : ℝ):ℂ)/4 ∧ _
  dsimp only
  simp only [sqr]
  constructor
  · apply Complex.ext <;> norm_num [Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  · change Q (u+1 • v)+Q (u+(-1:ℂ) • v)+Q (u+Complex.I • v)+Q (u+(-Complex.I) • v) = 4*(Q u+Q v)
    simp only [sqr]
    norm_num [Complex.mul_re]
    ring

end GroundCell
end ThermalCrystals.Ground
