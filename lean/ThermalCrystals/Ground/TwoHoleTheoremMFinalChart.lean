import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart
import ThermalCrystals.Ground.TheoremJBSourceGeometry

/-! # Uniform chart for the physical tested receiver law -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)

/-- Auxiliary witnesses for applying the physical off-axis law. They
are selected after the receiver radius and before the test vectors. -/
structure TheoremMTestChart (E : GroundCell M l hl)
    (hn : 2 ≤ M.q*l^3) (hn' : M.q*l^3 = n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) (δ L : ℝ) where
  a : ℝ
  sep : ChartSeparated M c a
  fit : ‖toCoordCLM S‖ * L < 1 / 2
  geo : ∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
    x ∈ ball (0 : Phys) (greenInjectivityRadius S) ∧
    ‖greenProjection S x‖ ≤ δ / 2 / (l:ℝ) ∧ cellPoint S (R - c + y - x) ≠ 0
  sep0 : cellPoint S (R - c) ≠ 0
  sepY : ∀ y : Phys, ‖y‖ < L → cellPoint S (R - c + y - 0) ≠ 0
  far : SectorConfig n
  far_bound : ∀ i, 2 * (δ / (l:ℝ)) ≤ dist (cellPoint S c) (far i).1
  inj : L ≤ greenInjectivityRadius S
  shift : ℝ
  aux : E.NormingExteriorForm hn' g (cellPoint S c) (cellPoint S R) (8*δ/(l:ℝ)) shift
  cut : FieldTagCutoffs S
  left : EqOn cut.χ 1 (closedBall c L)
  right : EqOn cut.η 1 (closedBall R L)
  cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R δ z.1 z.2) (ball 0 L)
  Bd : ℝ
  inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
    ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ / (l : ℝ)),
      |E.twoHolePotentialIncrement hn' g (cellPoint S c) (cellPoint S R) z q| ≤ Bd
  Bs : ℝ
  selected : ∀ y ∈ closedBall (0 : Phys) L,
    |twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs

/-- The test chart works on every smaller common radius for any
representative of the Green function chosen by the receiver lifts. -/
theorem theoremM_test_chart (M : NeutralMotif Λ) (c : Phys)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) {r₀ s₀ : ℝ} (centres : TwoHoleCentreData M c p r₀ s₀) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ t > (0:ℝ), ∀ L, 0 < L → L ≤ t →
    ∃ N : ℕ, ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (hn' : M.q*l^3 = M.q*l^3-2+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      Nonempty (TheoremMTestChart E hn hn' g c (crystalNucleus M p) δ L) := by
  let R := crystalNucleus M p
  have ne : c ≠ R := centres.ne_centre.symm
  obtain ⟨δ₁,h₁,inc⟩ := exists_twoHole_increment_bound M ne
  obtain ⟨δ₂,h₂,mult⟩ := exists_twoHole_compact_multiplier M ne
  obtain ⟨δ₃,h₃,forms⟩ := exists_physical_normingExteriorForm M ne
  refine ⟨min δ₁ (min δ₂ (δ₃/8)), lt_min h₁ (lt_min h₂ (by positivity)), ?_⟩
  intro δ hδ small
  obtain ⟨u,v⟩ := le_min_iff.mp small
  obtain ⟨w,z⟩ := le_min_iff.mp v
  obtain ⟨a,ha,L₁,I⟩ := inc δ hδ u
  obtain ⟨b,hb,L₂,H⟩ := mult δ hδ w
  obtain ⟨C,_,L₃,Q⟩ := forms (8*δ) (by positivity) (by linarith)
  obtain ⟨t,ht,L₄,geom⟩ := twoHole_lift_geometry Λ centres.ne_centre
    (show 0 < 4*r₀ by linarith [centres.r₀_pos]) hδ
  have dist : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  let m := min a (min b ‖R-c‖)
  have pm : 0 < m := lt_min ha (lt_min hb dist)
  refine ⟨min t (m/2), lt_min ht (half_pos pm), ?_⟩
  intro L hL le
  have under := (le.trans (min_le_right _ _)).trans_lt (half_lt_self pm)
  obtain ⟨la,other⟩ := lt_min_iff.mp under
  obtain ⟨lb,ld⟩ := lt_min_iff.mp other
  obtain ⟨_,_,L₅,ladder⟩ := exists_fieldTagLadder Λ 0 hL (show L < 2*L by linarith)
  obtain ⟨L₆,pair⟩ := exists_selectedPair_bound Λ ld
  refine ⟨max (max (max L₁ L₂) (max L₃ L₄)) (max L₅ L₆), ?_⟩
  intro l large hl E hn hn' g
  have first := max_le_iff.mp large
  obtain ⟨⟨l₁,l₂⟩,⟨l₃,l₄⟩⟩ := And.intro
    (max_le_iff.mp (max_le_iff.mp first.1).1) (max_le_iff.mp (max_le_iff.mp first.1).2)
  obtain ⟨l₅,l₆⟩ := max_le_iff.mp first.2
  obtain ⟨Bd,bd⟩ := I l hl l₁ E hn' g la
  obtain ⟨fm,cm,em,_⟩ := H l hl l₂ E hn' g
  obtain ⟨aux⟩ := Q l hl l₃ E hn' g
  obtain ⟨fit,geo,p0,py,half⟩ := geom l hl l₄ L (le.trans (min_le_left _ _))
  obtain ⟨lad⟩ := ladder l l₅ hl c R
  obtain ⟨Bs,bs⟩ := pair l hl l₆ g
  obtain ⟨q,hq⟩ := exists_far_config (cellPoint (Λ.supercell l hl) c) (M.q*l^3-2)
  have cont := (E.continuousOn_twoHoleBMultiplier hn g c R δ fm
    cm.continuousOn em).mono (ball_subset_ball lb.le)
  exact ⟨⟨4*r₀, centres.sep_c, fit, geo, p0, py, q, fun i => half.trans_eq (hq i).symm,
    by linarith [lad.fits], C, aux, lad.cut 0, (lad.core 0).1, (lad.core 0).2, cont, Bd, bd, Bs, bs⟩⟩

end ThermalCrystals.Ground
