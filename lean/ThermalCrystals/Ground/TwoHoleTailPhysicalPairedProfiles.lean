import ThermalCrystals.Ground.TwoHoleTailPhysicalJointProfiles
import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementMoments
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedScales
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairCut

/-! Select the common statement form before the output depth. At
each depth choose the fine profile, ladder radii, moment, cutoff and
step sequence before the supercell and the weight exponents. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain GateKinetic Transport LiftRegularity

local notation "μ" => (volume : Measure Phys)

structure PhysicalPairProfile (top : ℕ) where
  a : ℝ
  b : ℝ
  hb : 0 < b
  ba : b ≤ a
  r : ℝ
  hr : 0 < r
  rb : r ≤ b/2
  Cf : ℝ
  hf : 0 ≤ Cf
  D : ℝ
  hD : 1 ≤ D
  K : ℕ → ℝ
  B : ℕ → ℝ
  hK : ∀ j, 0 ≤ K j
  hB : ∀ j, 0 ≤ B j
  Cm : ℝ
  hm : 0 ≤ Cm
  t : ℝ
  ht : 0 < t
  tr : t < r/8
  small : t ≤ 1
  s : ℝ
  hs : 0 < s
  sb : s ≤ b/4
  scales : PhysicalPairScales top b t
  room : (2*(top:ℝ)+2)*scales.h₀ ≤ s
  cut : PhysicalPairCut b
  A : ℝ
  hA : 0 ≤ A
  L : ℕ

def PhysicalPairCells {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs qmax δg : ℝ) {top : ℕ} (P : PhysicalPairProfile top) : Prop :=
  ∀ l ≥ P.L, ∀ (hl : 1 ≤ l),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let δf := ((8*δg)/(2:ℝ)^top)/16
    ∃ inner : FieldTagLadder S 0 c R (3*P.b/4) (7*P.b/8) P.A,
      (∀ x y, |(inner.cut 0).χ (x+c) * (inner.cut 0).η (y+R)| ≤ 1) ∧
      ∀ (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
        (hN : M.q*l^3 = (M.q*l^3-2)+2) (gr : GreenLocalRepresentative S Γ.cell.green),
      ∃ Q : Γ.NormingExteriorForm hN gr X Y (δf/(l:ℝ)) P.Cf,
        HasPhysicalConormalCharts Q P.b P.r P.D P.hD P.K P.B ∧
        Nonempty (PhysicalSecondTagFields Q P.a P.D P.K) ∧ JointPotentialMatrix Q P.b ∧
        ∀ p q : ℝ, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax → ∀ j ≤ top,
          ∫⁻ z in closedBall (0:Phys) P.t ×ˢ ball (0:Phys) P.s,
            ‖twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j)
              (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal P.Cm

private theorem pair_profile_radii {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∃ t > (0:ℝ), t < r/8 ∧ t ≤ 1 ∧ t < a/2 ∧
      ∃ s > (0:ℝ), s ≤ b/4 ∧ s ≤ a/2 := by
  let t := min (min (r/16) 1) (a/4)
  have left : t ≤ min (r/16) 1 := min_le_left _ _
  have right : t ≤ a/4 := min_le_right _ _
  have cap : t ≤ r/16 := left.trans (min_le_left _ _)
  exact ⟨t, by unfold t; positivity, by linarith only [cap, hr], left.trans (min_le_right _ _),
    by linarith only [right, ha], min (b/4) (a/2), by positivity, min_le_left _ _, min_le_right _ _⟩

theorem physical_paired_profiles {Λ : Lattice} (M : NeutralMotif Λ)
    {c R : Phys} (hne : c ≠ R) (top : ℕ) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Cs ≥ (0:ℝ), ∃ Ls : ℕ,
    (∀ l (hl : 1 ≤ l), Ls ≤ l → ∀ (Γ : GroundCell M l hl) {n : ℕ}
      (hN : M.q*l^3 = n+2) (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      Nonempty (Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) ((δ/2)/(l:ℝ)) Cs)) ∧
    ∃ u > (0:ℝ), ∀ i : ℕ, i ≤ 4 → ∃ rad > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ u →
    ∀ qmax : ℝ, 0 ≤ qmax → ∀ r_obs : ℝ, r_obs < u →
    ∃ P : PhysicalPairProfile top, Ls ≤ P.L ∧
      rad ≤ P.t/(2*((top:ℝ)+2)) ∧ rad ≤ P.scales.h₀ ∧
      PhysicalPairCells M c R η hη r_obs qmax (δ/(2:ℝ)^i) P := by
  obtain ⟨d₁, h₁, profiles⟩ := physical_joint_profiles M hne
  obtain ⟨d₂, h₂, moments⟩ := physical_statement_rung_moments M hne top
  refine ⟨min d₁ d₂, lt_min h₁ h₂, ?_⟩
  intro δ hd small
  obtain ⟨Cs, hCs, Ls, statement, fine⟩ := profiles δ hd (small.trans (min_le_left _ _))
  obtain ⟨u, hu, smear⟩ := moments δ hd (small.trans (min_le_right _ _))
  refine ⟨Cs, hCs, Ls, statement, u, hu, ?_⟩
  intro i hi
  obtain ⟨a, _, b, hb, ba, r, hr, rb, Cf, hf, _, D, hD, K, B, hK, hB, Lf, late, cells⟩ :=
    fine i top
  obtain ⟨t, ht, tr, unit, tu, s, hs, sb, su⟩ := pair_profile_radii hu hb hr
  obtain ⟨scales, _, room⟩ := physical_paired_scales ht hs sb hr top
  obtain ⟨cut⟩ := physical_pair_cut hb
  have pos : 0 < t/(2*((top:ℝ)+2)) := div_pos ht (by positivity)
  refine ⟨min (t/(2*((top:ℝ)+2))) scales.h₀, lt_min pos scales.pos, ?_⟩
  intro η ρ hη hρ qmax hq r_obs hr_obs
  obtain ⟨Cm, hm, moment⟩ := smear η hη hρ qmax hq r_obs hr_obs
  obtain ⟨A, hA, Lm, ladder⟩ := moment b hb
  let P : PhysicalPairProfile top := ⟨a,b,hb,ba,r,hr,rb,Cf,hf,D,hD,K,B,hK,hB,Cm,hm,
    t,ht,tr,unit,s,hs,sb,scales,room,cut,A,hA,max Lf Lm⟩
  refine ⟨P, late.trans (le_max_left _ _), min_le_left _ _, min_le_right _ _, ?_⟩
  intro l large hl S X Y Z ζ δf
  change max Lf Lm ≤ l at large
  obtain ⟨inner, bound, pay⟩ := ladder l ((le_max_right _ _).trans large) hl
  refine ⟨inner, bound, ?_⟩
  intro Γ hn hN gr
  obtain ⟨Q, F, _, mat, charts⟩ := cells l hl ((le_max_left _ _).trans large) Γ hN gr
  refine ⟨Q, charts, F, mat, ?_⟩
  intro p q hp hp' hq hq' j hj
  exact pay Γ hn gr i hi p q hp hp' hq hq' j hj t s tu su

end ThermalCrystals.Ground.GroundCell
