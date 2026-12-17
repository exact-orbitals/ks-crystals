import ThermalCrystals.Ground.PhysicalOriginalChartLaw

/-! # Normal entry from the supported Γ to the frozen mixed mode equation -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine LiftRegularity GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)
local notation "volY" => (volume : Measure Phys)
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "Kₛ" => ColumnSpace' S ns

/-- The original complex Γ law, with the physical cutoff commutator, gives
the real form identity used on the varying graph. No spectator mask on the
test and no differentiated or projected equation is assumed. -/
theorem physicalFrozenModeData_realTest (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (small : b≤a)
    (cut : FieldTagCutoffs S) (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    (U : Lp Q.Carrier 2 volP) (hu : (fun z => Q.evaluation (U z)) =ᵐ[volP] fun z =>
      (cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge (twoHoleSiteCharge M l hl (greenProjection S R)) z.2) •
        twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ
          (Γ.twoColumn hn (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2)))
    {V W : Set Phys} (mV : MeasurableSet V) (cover : V⊆W) (compact : IsCompact W) (vy : V⊆ball 0 b)
    (φ : Phys → ℝ) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (fx : tsupport φ⊆ball 0 b)
    (px : ∀ x∈ball (0:Phys) b, cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y∈V, cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) (t : PhysicalColumnFormTest Q.evaluation mV) :
    (Γ.physicalFrozenModeData hn F G cut U).realTest C φ (embed Q.evaluation mV t.val.fst)
      (fun i => t.val.snd i) t.val.fst.val := by
  let data := Γ.physicalFrozenModeData hn F G cut U
  let ψ := fun x => (φ x:ℂ)
  have ph := physical_ofReal_test φ sφ cφ
  have inside : tsupport ψ⊆ball 0 b := ph.2.2.1 ▸ fx
  have law := Γ.frozen_graph_balance_of_joint hn F G small cut ix iy U hu mV cover compact vy t ph.1 ph.2.1 inside
    (fun x hx => px x (inside (subset_tsupport ψ hx))) py
  have norms := Γ.physicalFrozenModeData_inputs hn F G cut U
  have realval := Γ.physicalFrozenModeData_value hn F G cut U hu
  have prod : data.signedProducts C ψ (embed Q.evaluation mV t.val.fst) (fun i => t.val.snd i) t.val.fst.val
      (fun z => Q.evaluation (U z)) := law.2.2
  exact data.realTest_of_signed C φ sφ cφ _ _ _ _ realval (Lp.memLp _) norms.1 norms.2.1 norms.2.2.1
    norms.2.2.2.1 norms.2.2.2.2.1 prod

/-- An actual supported, gauged physical Γ gives one normal Cartesian mixed
energy law before harmonic projection. The compact y support is retained for
every test, with the full commutator included in the same ambient source. -/
theorem twoColumn_original_frozen_chart (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (ha : 0<a) (hD : 1≤D)
    (small : b≤a) (hδ : 0<δ) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S)) :
    ∃ U : Lp Q.Carrier 2 volP, ((fun z => Q.evaluation (U z)) =ᵐ[volP] (Γ.physicalFrozenModeData hn F G cut U).value) ∧
    ∀ {V W : Set Phys} (mV : MeasurableSet V), V⊆W → IsCompact W → V⊆ball 0 b →
      (∀ x∈ball (0:Phys) b, cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1) →
      (∀ y∈V, cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) →
      PhysicalFrozenChartLaw Q.evaluation (physicalEvaluation_injective Q) (F.lp 0 Fin.elim0)
        (F.varyingDomain ha hD) mV b C (Γ.physicalFrozenModeData hn F G cut U) := by
  have inj : Function.Injective Q.evaluation := physicalEvaluation_injective Q
  let joint := Γ.twoColumn_joint_gauged_form hn c R hδ Q.evaluation inj Q.mem_domain_iff cut
    (twoHoleSiteCharge M l hl (greenProjection S R))
  let U := joint.choose
  have rep := joint.choose_spec
  let data := Γ.physicalFrozenModeData hn F G cut U
  have ev := Γ.physicalFrozenModeData_value hn F G cut U rep
  refine ⟨U,ev,?_⟩
  intro V W mV cover compact vy px py
  have rows := Γ.twoColumn_physical_varying_rows hn F ha hD hδ cut
  have bounds := Γ.physicalFrozenModeData_inputs hn F G cut U
  have ambient := exists_curry_physical_L2 bounds.2.2.2.2.2
  have rem := signed_remainder_source F G ha hD U
  exact physicalFrozenChartLaw_of_tests Q.evaluation inj (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)
    mV b C data U ev (F.lp_ae 0 Fin.elim0) (fun _ => rfl) rows ambient rem
    (fun φ sφ cφ fx t => Γ.physicalFrozenModeData_realTest hn F G small cut ix iy U rep mV cover compact vy
      φ sφ cφ fx px py t)

end GroundCell
end ThermalCrystals.Ground
