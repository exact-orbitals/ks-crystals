import ThermalCrystals.Ground.PhysicalConormalNativeChart
import ThermalCrystals.Ground.GenericSelectedPairJointJets
/-! # Uniform physical conormal charts of all finite orders for the original ensemble -/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic LiftRegularity ColumnEngine TransverseDomain GroundCell
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ}

/-- Native complex angular charts on one fixed supported transverse realization.
The physical sizes, kinetic normalization and jet constants are independent of the
mask, input column and finite order. -/
def HasPhysicalConormalCharts (Q : Γ.NormingExteriorForm hN gr X Y δ C)
    (b r D : ℝ) (hD : 1≤D) (K B : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) {Y₀ : Set Phys} (mY : MeasurableSet Y₀), Y₀⊆ball 0 b →
  ∀ {g : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η),
    let J := conormalGate Q (conormalAlpha_pos hD) mY d sg η sm comp
    ∃ A : J.ChartForm (ball 0 r) k (n*3) 0 ((2*D)*(2*conormalJetCap K k+conormalJetCap B k)) ((2*D)*conormalJetCap B k),
      (∀ x, ‖x‖<b → ∀ u v, A.action x u v=(2*D) • ∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)) ∧
      (∀ x, ‖x‖<b → ∀ u v, A.pair x u v=(2*D) • ∫ y in Y₀, conormalPairIncrement gr X Y (x,y) •
        inner ℂ (Q.evaluation (u.val y)) (Q.evaluation (v.val y))) ∧
      ∀ i, A.derivative i=Real.sqrt (2*D) •
        conormalSpectatorDerivative (Q:=Q) mY (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) η
          (sm.continuous.memLp_top_of_hasCompactSupport comp volume)

end GroundCell

/-- The normalized conormal chart, the second-tag fields and the original joint
potential matrix belong to the same norming form. The chart scales are chosen
before the supercell and its ground state. -/
theorem exists_physical_conormal_chart_data {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ b > (0:ℝ), b≤a ∧ ∃ r > (0:ℝ), r≤b ∧
      ∃ C ≥ (0:ℝ), ∃ D : ℝ, ∃ hD : 1≤D, ∃ K B : ℕ → ℝ, (∀ i, 0≤K i) ∧ (∀ i, 0≤B i) ∧
      ∃ L : ℕ, ∀ l (hl : 1≤l), L≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
        (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      let S := Λ.supercell l hl
      let X := greenProjection S c
      let Y := greenProjection S R
      ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C,
        Nonempty (PhysicalSecondTagFields Q a D K) ∧ JointPotentialMatrix Q b ∧ HasPhysicalConormalCharts Q b r D hD K B := by
  obtain ⟨p,hp,B,bn,Lp,pair⟩ := twoHoleSelectedPairIncrement_joint_jets Λ ne
  obtain ⟨δ₀,hδ₀,pick⟩ := exists_physical_jointPotentialMatrix M ne
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hd sm
  obtain ⟨a,ha,b,hb,ba,C,hC,D,hD,K,nn,La,fields⟩ := pick δ hd sm
  let s := min b p
  have hs : 0<s := lt_min hb hp
  have sb : s≤b := min_le_left ..
  have sp : s≤p := min_le_right ..
  obtain ⟨r,hr,rs,rsmall⟩ := exists_conormal_coercive_radius hs hD (nn 1)
  have small : K 1*r≤1/(2*D) := by
    let x : Phys := EuclideanSpace.single (0 : Fin 3) r
    have ex : ‖x‖=r := by simp [x,Real.norm_of_nonneg hr.le]
    simpa only [ex] using rsmall x ex.le
  refine ⟨a,ha,s,hs,sb.trans ba,r,hr,rs,C,hC,D,hD,K,B,nn,bn,max La Lp,?_⟩
  intro l hl large Γ n hN gr S X Y
  obtain ⟨Q,⟨F⟩,mat⟩ := fields l hl ((le_max_left ..).trans large) Γ hN gr
  have mat' : JointPotentialMatrix Q s := ⟨fun i t z h => mat.jets i t z (h.trans sb)⟩
  let G := F.fullFields mat' hs (sb.trans ba) nn
  have laws := pair l ((le_max_right ..).trans large) hl Γ.cell.green_eq gr
  have pos (z : Phys × Phys) (hz : z∈ball 0 s) : ‖z.1‖≤p ∧ ‖z.2‖≤p := by
    have h := (mem_ball_zero_iff.mp hz).le.trans sp
    simpa only [Prod.norm_def,max_le_iff] using h
  have reg : ContDiffOn ℝ ∞ (conormalPairIncrement gr X Y) (ball 0 s) := fun z hz =>
    (laws z.1 z.2 (pos z hz).1 (pos z hz).2).2.1.contDiffWithinAt
  have capB (i : ℕ) (z : Phys × Phys) (hz : z∈ball 0 s) : ‖iteratedFDeriv ℝ i (conormalPairIncrement gr X Y) z‖≤B i :=
    ((laws z.1 z.2 (pos z hz).1 (pos z hz).2).2.2 i).2
  refine ⟨Q,⟨F⟩,mat',?_⟩
  intro k Y₀ mY cap g d sg η smη comp
  exact F.exists_physical_conormal_chart G mat' (sb.trans ba) nn hD k hr rs small B bn reg capB mY cap d sg η smη comp

end ThermalCrystals.Ground
