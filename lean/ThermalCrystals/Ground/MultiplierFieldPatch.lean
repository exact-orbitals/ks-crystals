module

public import ThermalCrystals.Ground.MultiplierFieldPotential
public import ThermalCrystals.Ground.TwoHoleRegularMultiplier

/-! # A common observation patch for the two restored field identities -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open Interacting Spectator
namespace SpectatorSymbol

/-- The clearing required at a single tagged position, for the spectators and all nuclei other than
the nucleus at the centre. -/
def clearAt {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l) (c : Phys) {n : ℕ}
    (q : SectorConfig n) (r : ℝ) (y : Phys) : Prop :=
  let S := Λ.supercell l hl
  (∀ i, TorusDistGe S r ((q i).1-greenProjection S (c+y))) ∧
  (∀ j t, nucleusCell M l hl j t ≠ greenProjection S c → TorusDistGe S r (greenProjection S (c+y)-nucleusCell M l hl j t))

/-- Choose a positive physical smear radius and chart radius before the cell size,
the Green representative, the ensemble and all exterior configurations. -/
theorem exists_restored_clearance {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) {δ : ℝ} (hδ : 0<δ) :
    ∃ a> (0:ℝ), ∃ L : ℕ, ∀ l (hl : 1≤l), L≤l →
      let S := Λ.supercell l hl
      a < greenInjectivityRadius S ∧ ∀ {n : ℕ} (q : twoHoleExteriorSet n (greenProjection S c)
        (greenProjection S R) (δ/(l:ℝ))) (v : Phys), ‖v‖<a →
          clearAt M l hl c q.val a v ∧ clearAt M l hl R q.val a v := by
  obtain ⟨dc,hc,nc⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨dR,hR,nR⟩ := exists_crystalNucleus_clearance M R
  let k := ‖toCoordCLM Λ‖
  let a := min (δ/(k+1)) (min (dc/2) (dR/2))
  have hk : 0 ≤ k := norm_nonneg _
  have ha : 0<a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have fit : k*(a+a)<2*δ := by
    have h := (le_div_iff₀ (show 0<k+1 by positivity)).mp (show a≤δ/(k+1) from min_le_left ..)
    nlinarith
  obtain ⟨L,inj⟩ := exists_supercell_injectivity_gt Λ a
  refine ⟨a,ha,L,?_⟩
  intro l hl large S
  refine ⟨inj l hl large,?_⟩
  intro n q v hv
  have near (u : Phys) : dist (u+v) u ≤ a := by simpa only [dist_eq_norm,add_sub_cancel_left] using hv.le
  have out (i : Fin n) := twoHoleSupport_excludes_orbitals (p := (0,0,0,q.val)) hl
    (near c) (near R) fit fit q.property i
  have ac : a≤dc/2 := (min_le_right ..).trans (min_le_left ..)
  have aR : a≤dR/2 := (min_le_right ..).trans (min_le_right ..)
  exact ⟨⟨fun i => torusDist_of_notMem_orbital (p:=q.val i) (out i).1,twoHole_nuclear_clearance M l hl nc (by linarith)⟩,
    ⟨fun i => torusDist_of_notMem_orbital (p:=q.val i) (out i).2,twoHole_nuclear_clearance M l hl nR (by linarith)⟩⟩

theorem clearAt.mono {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} {c : Phys} {n : ℕ}
    {q : SectorConfig n} {r a : ℝ} (h : r≤a) {v : Phys} (clear : clearAt M l hl c q a v) :
    clearAt M l hl c q r v :=
  ⟨fun i z hz => h.trans (clear.1 i z hz),fun j t ht z hz => h.trans (clear.2 j t ht z hz)⟩

/-- A single smooth signed field on either hole is evaluated through the same coordinate symbol used
in the cutoff with spin. -/
def restoredVector {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l) (H : Cell → ℝ)
    (η : NeutralSmear) (c : Phys) {n : ℕ} (q : SectorConfig n) (x : Phys) : Phys :=
  let S := Λ.supercell l hl
  twoHoleRestoredIonic M l hl H η c (twoHoleSiteCharge M l hl (greenProjection S c)) (c+x)+
    neutralField S H η (List.ofFn fun i => (-1,(q i).1)) (greenProjection S (c+x))

/-- Uniform exterior clearances give local derivatives for the restored field at either observation.
-/
theorem exists_restored_derivatives {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) {δ : ℝ} (hδ : 0<δ) :
    ∃ a>(0:ℝ), ∃ L : ℕ, ∀ l (hl : 1≤l), L≤l → ∀ {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H)
      (η : NeutralSmear) {r : ℝ}, GreenSmear r η.profile → r≤a →
      ∀ {n : ℕ}, M.q*l^3=n+2 →
      ∀ q : twoHoleExteriorSet n (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)),
      ∀ x : Phys, ‖x‖<a →
      let S := Λ.supercell l hl
      (HasFDerivAt (fun y => twoHoleOneTagIncrement M l hl g (greenProjection S c) y q.val)
        ((InnerProductSpace.toDual ℝ Phys) (restoredVector M l hl H η c q.val x)) x) ∧
      (HasFDerivAt (fun y => twoHoleOneTagIncrement M l hl g (greenProjection S R) y q.val)
        ((InnerProductSpace.toDual ℝ Phys) (restoredVector M l hl H η R q.val x)) x) := by
  obtain ⟨a,ha,L,h⟩ := exists_restored_clearance M c R hδ
  refine ⟨a,ha,L,?_⟩
  intro l hl large H hH g η r hη hr n hn q x hx S
  obtain ⟨inj,cap⟩ := h l hl large
  have hball : x ∈ ball (0:Phys) a := mem_ball_zero_iff.mpr hx
  have inside : ∀ᶠ y in 𝓝 x, y ∈ ball (0:Phys) a := isOpen_ball.mem_nhds hball
  have near := inside.mono (fun y hy => cap q y (mem_ball_zero_iff.mp hy))
  have hit := mem_ball_zero_iff.mpr (hx.trans inj)
  exact ⟨oneTag_restored_gradient M hl hH g η hη (hr.trans_lt inj) hn c q.val x hit (near.mono fun _ b => b.1.mono hr),
    oneTag_restored_gradient M hl hH g η hη (hr.trans_lt inj) hn R q.val x hit (near.mono fun _ b => b.2.mono hr)⟩

end SpectatorSymbol
end ThermalCrystals.Ground
