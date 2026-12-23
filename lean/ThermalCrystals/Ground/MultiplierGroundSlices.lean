module

public import ThermalCrystals.Ground.MultiplierGroundKineticJet
public import ThermalCrystals.Ground.MultiplierBound
public import ThermalCrystals.Ground.TwoTagExteriorFieldCutoff
public import ThermalCrystals.ShortForceBound
public import ThermalCrystals.EuclideanCalculus

/-! # Chart and spectator coordinates of the two signed ground field masks -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ColumnRegularity

namespace FieldTagCutoffs
variable {S : Lattice}
local notation "X" => Euclid 6

/-- Translate just one of the original tag positions along its Cartesian axis. -/
def line (c : FieldTagCutoffs S) (z : X) (j : Fin 6) : ℝ → ℝ :=
  Fin.addCases (fun (a : Fin 3) (s : ℝ) => c.χ (s • EuclideanSpace.single a 1+(jointTagCoords z).1)*c.η (jointTagCoords z).2)
    (fun a s => c.χ (jointTagCoords z).1*c.η (s • EuclideanSpace.single a 1+(jointTagCoords z).2)) j

theorem line_zero (c : FieldTagCutoffs S) (z : X) (j : Fin 6) :
    c.line z j 0=jointTagCutoff c.χ c.η z := by
  refine Fin.addCases (m:=3) (n:=3) (fun a => ?_) (fun a => ?_) j <;> simp only [line,Fin.addCases_left,Fin.addCases_right,zero_smul,zero_add,jointTagCutoff]

theorem line_deriv (c : FieldTagCutoffs S) (z : X) (j : Fin 6) :
    HasDerivAt (c.line z j) (c.delta j z) 0 := by
  have one {f : Phys → ℝ} (smooth : ContDiff ℝ ∞ f) (x : Phys) (a : Fin 3) :
      HasDerivAt (fun s : ℝ => f (s • EuclideanSpace.single a 1+x)) (gradient f x a) 0 := by
    rw [gradient_apply_single]
    let e : Phys := EuclideanSpace.single a 1
    have path : HasDerivAt (fun s : ℝ => s • e+x) e 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).add_const x
    have hf : HasFDerivAt f (fderiv ℝ f x) ((0:ℝ) • e+x) := by
      simpa using (smooth.differentiable (by simp) x).hasFDerivAt
    exact hf.comp_hasDerivAt _ path
  refine Fin.addCases (m:=3) (n:=3) (fun a => ?_) (fun a => ?_) j
  · simpa only [line,delta,Fin.addCases_left] using
      (one c.sx (jointTagCoords z).1 a).mul_const (c.η (jointTagCoords z).2)
  · simpa only [line,delta,Fin.addCases_right] using
      (one c.sy (jointTagCoords z).2 a).const_mul (c.χ (jointTagCoords z).1)
end FieldTagCutoffs

/-- A wider exterior cutoff bounds the squared mass and the entire gradient cost of the
narrow cutoff at every configuration, uniformly in the number of spectators. -/
theorem twoHole_padded_gradient :
    ∃ K ≥ (0:ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1≤l) (n : ℕ) (c R : Cell) {δ : ℝ}, 0<δ →
      ∀ q : SectorConfig n, let S := Λ.supercell l hl
      let J := twoHoleSmoothRep n c R (2*δ)
      let A := twoHoleSmoothRep n c R δ
      let d := twoHoleSmoothFirstDerivatives S n c R (2*δ)
      (J q)^2 ≤ (A q)^2 ∧ (∑ i, ∑ j, (d.d i j q)^2) ≤ (K*‖toCoordCLM Λ‖^2/((l:ℝ)*(2*δ))^2)*(A q)^2 := by
  obtain ⟨K,hK,bound⟩ := twoHoleSmoothFirstDerivatives_bound
  refine ⟨K,hK,?_⟩
  intro Λ l hl n c R δ hδ q S J A d
  let p : TwoColumnIndex n := (0,0,0,q)
  have pad : J q*A q=J q := twoHoleSmooth_padded_mul c R hδ n p
  have cap : (J q)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (twoHoleSmooth_nonneg c R (2*δ) n p) (twoHoleSmooth_le_one c R (2*δ) n p) 2
    exact h.trans_eq (one_pow 2)
  constructor
  · calc (J q)^2 = (J q)^2*(A q)^2 := by rw [←mul_pow,pad]
         _ ≤ _ := (mul_le_mul_of_nonneg_right cap (sq_nonneg _)).trans_eq (one_mul _)
  have grad (i j) : (d.d i j q)^2 = (d.d i j q)^2*(A q)^2 := by
    rw [←mul_pow,show d.d i j q*A q=d.d i j q from twoHoleSmoothDerivative_padded S n c R hδ i j p]
  calc
    (∑ i, ∑ j, (d.d i j q)^2) = (∑ i, ∑ j, (d.d i j q)^2)*(A q)^2 := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => grad i j
    _ ≤ _ := mul_le_mul_of_nonneg_right (bound Λ l hl n c R (2*δ) (by positivity) q) (sq_nonneg _)

namespace FieldTagCutoffs
variable {S : Lattice} {n : ℕ}
local notation "X" => Euclid 6
local notation "Idx" => (Fin 6) ⊕ (Fin n × Fin 3)
/-- The displacement of one spectator coordinate along its Cartesian axis. -/
def displaceAxis (S : Lattice) (i : Fin n × Fin 3) (q : SectorConfig n) (u : ℝ) :=
  sectorDisplace S (sectorAxis i.1 i.2 u) q

private theorem step_first {g : Rep n} (G : FirstDerivatives S g) (i : Fin n × Fin 3) (q : SectorConfig n) :
    HasDerivAt (fun u => g (displaceAxis S i q u)) (G.d i.1 i.2 q) 0 := by
  have h : HasDerivAt (fun u => g (displaceAxis S i q u)) (G.d i.1 i.2 (displaceAxis S i q 0)) 0 := G.first i.1 i.2 q 0
  simpa only [displaceAxis,sectorDisplace_axis_zero] using h

/-- The field and count remain fixed along a tag displacement; along a spectator
displacement they are the original periodic functions. All mask derivatives are
ordinary first derivatives on these same physical paths. -/
def fieldSlices (cut : FieldTagCutoffs S) (z : X) (q : SectorConfig n)
    (m s J : Rep n) (dm : FirstDerivatives S m) (ds : FirstDerivatives S s)
    (dJ : FirstDerivatives S J) (wide wideTag A B D : ℝ)
    (hs : 1 ≤ s q) (hj : (J q)^2≤wide^2)
    (hgrad : (∑ i, ∑ j, (dJ.d i j q)^2) ≤ B*wide^2)
    (ht : (jointTagCutoff cut.χ cut.η z)^2 ≤ wideTag^2)
    (htag : (∑ j, (cut.delta j z)^2) ≤ A*wideTag^2)
    (hf : (∑ i, ∑ j, (dm.d i j q)^2) ≤ D*s q)
    (hc : (∑ i, ∑ j, (ds.d i j q)^2) ≤ D*s q) :
    PaddedFieldSlices Idx (m q) (s q) (jointTagCutoff cut.χ cut.η z*J q) (wideTag*wide) (A+B) D where
  field := Sum.elim (fun _ _ => m q) (fun i u => m (displaceAxis S i q u))
  count := Sum.elim (fun _ _ => s q) (fun i u => s (displaceAxis S i q u))
  mask := Sum.elim (fun j u => cut.line z j u*J q) (fun i u => jointTagCutoff cut.χ cut.η z*J (displaceAxis S i q u))
  df := Sum.elim (fun _ => 0) (fun i => dm.d i.1 i.2 q)
  ds := Sum.elim (fun _ => 0) (fun i => ds.d i.1 i.2 q)
  dm := Sum.elim (fun j => cut.delta j z*J q) (fun i => jointTagCutoff cut.χ cut.η z*dJ.d i.1 i.2 q)
  field_zero := by rintro (j|i) <;> simp [displaceAxis,sectorDisplace_axis_zero]
  count_zero := by rintro (j|i) <;> simp [displaceAxis,sectorDisplace_axis_zero]
  mask_zero := by rintro (j|i) <;> simp [displaceAxis,sectorDisplace_axis_zero,line_zero]
  field_deriv := by
    rintro (j|i)
    · exact hasDerivAt_const 0 _
    · exact step_first dm i q
  count_deriv := by
    rintro (j|i)
    · exact hasDerivAt_const 0 _
    · exact step_first ds i q
  mask_deriv := by
    rintro (j|i)
    · exact (cut.line_deriv z j).mul_const _
    · exact (step_first dJ i q).const_mul (jointTagCutoff cut.χ cut.η z)
  count_one := hs
  dominated := by simpa only [mul_pow] using mul_le_mul ht hj (sq_nonneg _) (sq_nonneg _)
  field_gradient := by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,zero_add,Fintype.sum_prod_type] using hf
  count_gradient := by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero,zero_add,Fintype.sum_prod_type] using hc
  mask_gradient := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,mul_pow,
      ←Finset.sum_mul,←Finset.mul_sum]
    have p := mul_le_mul htag hj (sq_nonneg _) ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans htag)
    have v := mul_le_mul ht hgrad (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact (add_le_add p v).trans_eq (by ring)

/-- The real mass-plus-localization cost seen by the scalar moment bound is exactly
the cost of the same two cutoffs that act on the ground column. -/
theorem fieldSlices_cost (cut : FieldTagCutoffs S) (z : X) (q : SectorConfig n)
    (c R : Cell) (δ : ℝ) (m s : Rep n) (dm : FirstDerivatives S m) (ds : FirstDerivatives S s)
    (hs : ∀ q, 1 ≤ s q) (wide wideTag A B D : ℝ)
    (hj : ((twoHoleSmoothRep n c R (2*δ)) q)^2 ≤ wide^2)
    (hgrad : (∑ i, ∑ j, ((twoHoleSmoothFirstDerivatives S n c R (2*δ)).d i j q)^2) ≤ B*wide^2)
    (ht : (jointTagCutoff cut.χ cut.η z)^2 ≤ wideTag^2)
    (htag : (∑ j, (cut.delta j z)^2) ≤ A*wideTag^2)
    (hf : (∑ i, ∑ j, (dm.d i j q)^2) ≤ D*s q) (hc : (∑ i, ∑ j, (ds.d i j q)^2) ≤ D*s q)
    (t : FieldTest) (b : Bool) :
    let g := t.spectatorCutoff b c R δ m s hs
    let G := t.spectatorCutoffFirst b c R δ m s dm ds hs
    let mask := jointTagCutoff cut.χ cut.η z
    let ps := cut.fieldSlices z q m s (twoHoleSmoothRep n c R (2*δ)) dm ds
      (twoHoleSmoothFirstDerivatives S n c R (2*δ)) wide wideTag A B D (hs q) hj hgrad ht htag hf hc
    ps.cost t b = (mask*g q)^2 + ∑ i : Idx,
      (Sum.elim (fun j => cut.delta j z*g q) (fun p : Fin n × Fin 3 => mask*G.d p.1 p.2 q) i)^2 := by
  intro g G mask ps
  let J := twoHoleSmoothRep n c R (2*δ)
  have base : (mask*J q)*t.value b (m q) (s q)=mask*g q := mul_assoc ..
  unfold PaddedFieldSlices.cost
  rw [base]
  apply congrArg ((mask*g q)^2+·)
  apply Finset.sum_congr rfl
  rintro (j|i) _
  · change (deriv (fun u => (cut.line z j u*J q)*t.value b (m q) (s q)) 0)^2 = _
    have d := ((cut.line_deriv z j).mul_const (J q)).mul_const (t.value b (m q) (s q))
    rw [d.deriv]
    exact congrArg (·^2) (mul_assoc ..)
  · have d := (step_first G i q).const_mul mask
    have curve : (fun u => (mask*J (displaceAxis S i q u))*t.value b (m (displaceAxis S i q u)) (s (displaceAxis S i q u))) =
        fun u => mask*g (displaceAxis S i q u) := funext fun _ => mul_assoc ..
    change (deriv (fun u => (mask*J (displaceAxis S i q u))*t.value b (m (displaceAxis S i q u)) (s (displaceAxis S i q u))) 0)^2 = _
    rw [curve,d.deriv]
    rfl

end FieldTagCutoffs
end ThermalCrystals.Ground
