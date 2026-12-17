import ThermalCrystals.Ground.NormingTaylorKernel
import ThermalCrystals.Ground.NormingPhysicalTaylorTest

/-! # The actual point-Coulomb Taylor tensor as a signed average of restored fields -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

theorem norming_pointTaylor_field_integral {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ r : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ}
    (hκ : GreenSmear r κ) (rρ : r≤ρ) {n : ℕ} (hN : M.q*l^3=n+2)
    (c R : Phys) {a t D : ℝ} (rt : r<t) (fit : ‖toCoordCLM Λ‖*(t+ρ)<2*a)
    (sep : ∀ p, crystalNucleus M p=c ∨ D≤‖c-crystalNucleus M p‖) (clear : t+ρ≤D)
    (inj : max t ρ<greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (a/(l:ℝ)) n p=1)
    (d : ℕ) (v : Fin (d+1) → Phys) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Z := twoHoleSiteCharge M l hl X
    let I := twoHoleRestoredIonic M l hl G η c Z
    iteratedFDeriv ℝ (d+1) (fun x => twoHoleOneTagIncrement M l hl g X x p.2.2.2) 0 v =
      ∫ z in closedBall (0:Phys) r, inner ℝ
        (I (c+z)+neutralField S G η (List.ofFn fun i => (-1,(p.2.2.2 i).1)) (greenProjection S (c+z)))
        (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v) := by
  intro S X Z I
  let q := p.2.2.2
  let P := normingRegularTag M l hl G η X (fun i => (q i).1)
  have ht := hκ.radius_pos.trans rt
  have hi := (le_max_right t ρ).trans_lt inj
  have eq := normingTaylorSymbol_eq_on_hole M l hl hG g η hη hN c R ht fit sep clear hi p one (Nat.succ_pos d) v
  have ne : ((d+1).factorial:ℝ)≠0 := by positivity
  have coeff : iteratedFDeriv ℝ (d+1) P 0 v=iteratedFDeriv ℝ (d+1)
      (fun x => twoHoleOneTagIncrement M l hl g X x q) 0 v := by
    apply (div_left_inj₀ ne).mp
    exact eq
  rw [←coeff]
  have mem : p∈twoHoleSupport X (greenProjection S R) (a/(l:ℝ)) n := by
    by_contra h
    change twoHoleSymbol X (greenProjection S R) (a/(l:ℝ)) n p=1 at one
    simp [twoHoleSymbol,h] at one
  have ei (x : Phys) (hx : ‖x‖<t) (i : Fin n) : TorusDistGe S ρ ((q i).1-(X+greenProjection S x)) := by
    have ex : dist (c+x) c≤t := by simpa [dist_eq_norm] using hx.le
    have exc := (twoHoleSupport_excludes_packets hl ex ((le_of_eq (dist_self R)).trans ht.le) fit fit mem i).1
    simpa only [greenProjection_add] using torusDist_of_notMem_packet (p:=q i) exc
  have nu (x : Phys) (hx : ‖x‖<t) (j) (s) (h : nucleusCell M l hl j s≠X) :
      TorusDistGe S ρ ((X+greenProjection S x)-nucleusCell M l hl j s) := by
    simpa only [greenProjection_add] using twoHole_nuclear_clearance M l hl sep
      (by linarith only [hx,clear] : ‖x‖+ρ ≤ D) j s h
  let C := 2*(pointShortMass κ/(S).vol)
  have mean : ∀ᶠ x : Phys in 𝓝 0, (∫ z, P (x+z) ∂twoHoleRadialLaw κ)=P x-C := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr rt))] with x hx
    have e := normingRegularTag_radial M l hl hG g η hη hi X q hκ rρ ((le_max_left ..).trans inj.le)
      ei nu x (by linarith only [mem_ball_zero_iff.mp hx])
    have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
    dsimp only at e
    rwa [two, neg_mul, ← sub_eq_add_neg] at e
  rw [norming_radial_tensor (normingRegularTag_smooth M l hl hG η hη X q) hκ C mean]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z _
  dsimp only
  rw [←inner_gradient_left]
  change inner ℝ (gradient (normingRegularTag M l hl G η (greenProjection S c) _) z) _*_=_
  rw [normingRegularTag_gradient M l hl hG η hη c]
end ThermalCrystals.Ground
