import ThermalCrystals.LocalWindowRadiusEvent
import ThermalCrystals.LocalBlobGatedWindow

/-! # Old physical tags and common radii in a projected supercell ball -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary

/-- In a ball of radius strictly below the lattice injectivity radius the
actual position of each old tag has a unique measurable physical lift,
even if the projected ball crosses a coordinate seam. -/
theorem windowGate_lift (S : Lattice) (z : Phys) {R : ℝ} (hR : 0≤R) (small : R<greenInjectivityRadius S) :
    let V := greenProjection S '' closedBall z R
    MeasurableSet V ∧ ∃ L : Cell → Phys, Measurable L ∧
      (∀ x ∈ closedBall z R, L (greenProjection S x)=x) ∧
      ∀ θ ∈ V, greenProjection S (L θ)=θ ∧ L θ ∈ closedBall z R := by
  classical
  intro V
  let C := closedBall z R
  let pr := fun x : C => greenProjection S x.val
  have inj : Function.Injective pr := by
    intro x y eq
    have zero (i : Fin 3) : (((toCoord S x.val i - toCoord S y.val i : ℝ) : UnitAddCircle))=0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun eq i)
    choose v hv using fun i => (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (zero i)
    have coord : (fun i => (v i:ℝ)) = toCoord S x.val - toCoord S y.val := by
      funext i; simpa using hv i
    have vec : greenLatticeVector S v = x.val-y.val := by
      rw [greenLatticeVector,coord]
      simpa only [fromCoord,Matrix.mulVec_sub,WithLp.toLp_sub] using
        (congrArg₂ (· - ·) (fromCoord_toCoord S x.val) (fromCoord_toCoord S y.val))
    by_cases h : v=0
    · have zv : greenLatticeVector S v=0 := by
        simp [h,greenLatticeVector,fromCoord]
        exact Matrix.mulVec_zero _
      exact Subtype.ext (sub_eq_zero.mp (vec.symm.trans zv))
    · have lower := (greenInjectivityRadius_spec S).2.2 v h
      rw [vec,← dist_eq_norm] at lower
      have upper := dist_triangle_right x.val y.val z
      have hx := mem_closedBall.mp x.property
      have hy := mem_closedBall.mp y.property
      linarith
  have mp : Measurable pr := (measurable_liftId S).comp measurable_subtype_coe
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall z R)
  have emb := mp.measurableEmbedding inj
  have range : Set.range pr=V := by ext θ; simp [pr,V,C]
  letI : Nonempty C := ⟨⟨z,mem_closedBall_self hR⟩⟩
  let L := fun θ => (emb.invFun θ).val
  have left (x) (hx : x ∈ C) : L (greenProjection S x)=x :=
    congrArg Subtype.val (emb.leftInverse_invFun (⟨x,hx⟩ : C))
  refine ⟨range ▸ emb.measurableSet_range,L,measurable_subtype_coe.comp emb.measurable_invFun,left,?_⟩
  rintro θ ⟨x,hx,rfl⟩
  rw [left x hx]
  exact ⟨rfl,hx⟩

/-- With a physical distance map chosen on the actual supercell, one radius
keeps at least half of the canonical high-inner, capped-outer probability.
The random inside labels and all exterior labels remain on the old space. -/
theorem gibbs_common_physical_window_radius {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl) (z : Phys) {Rbig : ℝ}
    (hR : 0≤Rbig) (small : Rbig<greenInjectivityRadius (Λ.supercell l hl))
    (U : Set Cell) (hU : MeasurableSet U) {r K A D W : ℝ}
    (hr : 0<r) (hK : 4≤K) (hA : 1≤A) (hW : 2≤W) :
    let S := Λ.supercell l hl
    let V := greenProjection S '' closedBall z Rbig
    let H := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount U x ∧ taggedCount V x ≤ 3*A*K}
    ∃ L : Cell → Phys, Measurable L ∧ (∀ x ∈ closedBall z Rbig, L (greenProjection S x)=x) ∧
      (∀ θ ∈ V, greenProjection S (L θ)=θ ∧ L θ ∈ closedBall z Rbig) ∧
      ∃ R ∈ Icc (D*r) ((D+1)*r), ENNReal.ofReal (1/2) * B.configurationLaw H ≤
        B.configurationLaw (((fun x => (x,R)) ⁻¹' windowRadiusEvent
          (fun x : SectorConfig (M.q*l^3) => by classical exact Finset.univ.filter fun i => (x i).1 ∈ V)
          (fun x i => ‖L (x i).1-z‖) r K A D W) ∩ H) := by
  intro S V H
  obtain ⟨hV,L,mL,left,right⟩ := windowGate_lift S z hR small
  exact ⟨L,mL,left,right,gibbs_common_window_radius B hU hV (fun θ => ‖L θ-z‖)
    ((mL.sub measurable_const).norm) hr hK hA hW⟩

end ThermalCrystals.BlobBudget
