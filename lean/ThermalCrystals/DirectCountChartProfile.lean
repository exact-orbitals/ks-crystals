import ThermalCrystals.DirectCountPhysicalProfile

/-! # Evaluation of compact count profiles on a single lifted chart -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

theorem shifted_projection (S : Lattice) (v : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    greenProjection S (fromCoord S (v+fun i => (m i:ℝ)))=toCell v := by
  change toCell (toCoord S (fromCoord S _))=toCell v
  rw [toCoord_fromCoord]
  funext i
  change ((v i+(m i:ℝ):ℝ):UnitAddCircle) = (v i:UnitAddCircle)
  rw [AddCircle.coe_add,show (((m i:ℝ):UnitAddCircle))=0 from
    (AddCircle.coe_eq_zero_iff _).mpr ⟨m i,by simp⟩,add_zero]

/-- A chart lift determines the periodization throughout the projected set
and all its seam images, also for derivatives supported in the same set. -/
theorem chart_periodized (S : Lattice) (L : Cell → Phys) {D : Set Phys}
    (left : ∀ x ∈ D, L (greenProjection S x)=x) {f : Phys → ℝ} (supp : tsupport f ⊆ D)
    (θ : Cell) : periodizedSmear S f θ = (greenProjection S '' D).indicator (fun t => f (L t)) θ := by
  classical
  by_cases inside : θ ∈ greenProjection S '' D
  · obtain ⟨q,hq,rfl⟩ := inside
    rw [indicator_of_mem (mem_image_of_mem _ hq),left q hq]
    change periodizedSmear S f (toCell (toCoord S q)) = _
    rw [periodizedSmear_toCell,tsum_eq_single (0 : Fin 3 → ℤ)]
    · change f (fromCoord S (toCoord S q+0))=f q
      rw [add_zero,fromCoord_toCoord]
    · intro m ne
      by_contra h
      let w := fromCoord S (toCoord S q+fun i => (m i:ℝ))
      have hw : w ∈ D := supp (subset_tsupport _ h)
      have proj : greenProjection S w=greenProjection S q := shifted_projection S _ _
      have eqn : w=q := (left w hw).symm.trans (proj ▸ left q hq)
      have coord := congrArg (toCoord S) eqn
      rw [show toCoord S w = _ from toCoord_fromCoord S _] at coord
      apply ne
      funext i
      have eqi := congrFun coord i
      change toCoord S q i + (m i:ℝ) = toCoord S q i at eqi
      exact_mod_cast (by linarith : (m i:ℝ) = 0)
  · rw [indicator_of_notMem inside]
    obtain ⟨v,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
      QuotientAddGroup.isOpenQuotientMap_mk : ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)))).surjective θ
    change periodizedSmear S f (toCell v)=0
    rw [periodizedSmear_toCell]
    have van (m : Fin 3 → ℤ) : f (fromCoord S (v+fun i => (m i:ℝ)))=0 := by
      by_contra ne
      exact inside ⟨_,supp (subset_tsupport _ ne),shifted_projection S v m⟩
    change (∑' m : Fin 3 → ℤ, f (fromCoord S (v+fun i => (m i:ℝ))))=0
    simp_rw [van,tsum_zero]

theorem chart_profile_gradient (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (L : Cell → Phys) {D : Set Phys} (left : ∀ x ∈ D, L (greenProjection S x)=x)
    (supp : tsupport f ⊆ D) (ℓ C : ℝ) (nonneg : ∀ x, 0 ≤ f x)
    (budget : ∀ x, (∑ j : Fin 3, (ℓ * fderiv ℝ f x (EuclideanSpace.single j 1))^2) ≤ C*f x)
    (θ : Cell) : let F := compactPhysicalProfile S h hc
    0 ≤ F.val θ ∧ (∑ j, (ℓ * F.d j θ)^2) ≤ C*F.val θ := by
  classical
  intro F
  have value := chart_periodized S L left supp θ
  have grad (j : Fin 3) := chart_periodized S L left ((tsupport_fderiv_apply_subset (f:=f) ℝ (EuclideanSpace.single j 1)).trans supp) θ
  change 0 ≤ periodizedSmear S f θ ∧ (∑ j, (ℓ*periodizedSmear S _ θ)^2) ≤ C*periodizedSmear S f θ
  simp_rw [value,grad]
  by_cases mem : θ∈greenProjection S '' D
  · simpa only [indicator_of_mem mem] using And.intro (nonneg (L θ)) (budget (L θ))
  · simp [indicator_of_notMem mem]

end ThermalCrystals.PhysicalBoundary
