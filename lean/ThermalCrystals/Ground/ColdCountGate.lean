import ThermalCrystals.Ground.ColdCountMoment
import ThermalCrystals.Ground.ColdCountCalibratedComparison
import ThermalCrystals.SharedCountAcceptedTrial
import ThermalCrystals.SharedCountSparseMass

/-!
# The restricted count gate on the ground law

The collar radius is selected using the actual configuration law. On the
empty collar strip, retaining only configurations with an interior pair gives
a smooth symmetric sector multiplier. Its derivatives are dominated by the
full gate, and the discarded mass has a superlinear exponential bound.
-/

noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate GateKinetic BlobBudget

private theorem law_pair_chamber_gate (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N))
    [IsProbabilityMeasure ν] (z : Phys)
    {r t ℓ K α b : ℝ} (hr : 0 < r) (ht : 2*r < t) (hℓ : 0 < ℓ) (scale : ℓ ≤ r)
    (fit : 2*r < greenInjectivityRadius S) (hK : 4 ≤ K)
    (L : Cell → Phys) (left : ∀ q ∈ closedBall z (t+ℓ), L (greenProjection S q)=q)
    (ξ ρ : WardPilot.Profile S) :
      let χ := physicalCountProfile S z hr
    let O := radialCoreBall S z t
    let g := gate (N := N) K α b χ ξ ρ
    let D := derivatives (N := N) K α b χ ξ ρ
    (∀ x, g x ≠ 0 → ∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) →
    ∃ (f : Rep N) (J : Derivatives S f),
      (∀ x, f x = if 2 ≤ taggedCount O x then g x else 0) ∧
      (∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ)=f x) ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ i j x, |J.d i j x| ≤ |D.d i j x|) ∧
      (∫ x, (g x)^2 ∂ν) ≤ (∫ x, (f x)^2 ∂ν) +
        Real.exp (-(1/2 : ℝ)*K^(1+α)) := by
  classical
  intro χ O g D strip
  obtain ⟨f,J,value,symm,absLe,der⟩ := select_interior_cardinality S z hℓ (by linarith : ℓ<t)
    L left 2 g D (symmetric K α b χ ξ ρ) strip
  refine ⟨f,J,value,symm,fun x => (absLe x).trans (abs_le_one (by linarith : 0≤K) χ ξ ρ x),der,?_⟩
  let E := {x : SectorConfig N | taggedCount (radialCoreBall S z (2*r)) x ≤ K/2}
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  let p := fun x => (g x)^2
  let q := fun x => (f x)^2
  have ip : Integrable p ν := (g.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have iq : Integrable q ν := (f.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have mono (x : SectorConfig N) :
      taggedCount (radialCoreBall S z (2*r)) x ≤ taggedCount O x := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,image_mono (closedBall_subset_closedBall ht.le) (mem_filter.mp hi).2⟩
  have inequality (x) : p x ≤ q x+E.indicator p x := by
    by_cases inside : x ∈ E
    · rw [indicator_of_mem inside]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [indicator_of_notMem inside,add_zero]
    change ¬ taggedCount (radialCoreBall S z (2*r)) x ≤ K/2 at inside
    have two : (2:ℝ) ≤ taggedCount O x := by linarith [mono x]
    change (g x)^2 ≤ (f x)^2
    have large : (2:ℝ) ≤ taggedCount (radialCoreBall S z t) x := two
    simp [value x,large]
  have averaged := integral_mono ip (iq.add (ip.indicator mE)) inequality
  change (∫ x, p x ∂ν) ≤ (∫ x, q x+E.indicator p x ∂ν) at averaged
  rw [integral_add iq (ip.indicator mE),integral_indicator mE] at averaged
  exact averaged.trans (add_le_add le_rfl (law_gate_low_count_mass S ν z hr fit K α b hK ξ ρ))

private theorem law_selected_gate_kinetic :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν] (z : Phys) {r a t ℓ : ℝ}
      (hr : 0<r) (ha : 0<a) (ht : 2*r<t) (_hℓ : 0<ℓ),
      ℓ≤r → 2*r≤a → t+2*r≤2*a → 2*a<greenInjectivityRadius S →
      ∀ (K α b m : ℝ), 0≤K → 0<b →
      let χ := physicalCountProfile S z hr
      let ξ := physicalCountProfile S z ha
      let ρ := physicalCollarProfile S z ℓ hr ht
      let G := derivatives (N := N) K α b χ ξ ρ
      let w := fun x : SectorConfig N =>
        lowerCountGate K α (profileCount χ.val x)*upperCountGate b (profileCount ξ.val x)
      let H := {x : SectorConfig N | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
      (3/4)*(∫ x, (w x)^2 ∂ν) ≤ m →
      ∀ {f : Rep N} (J : Derivatives S f),
      (∀ i j x, |J.d i j x| ≤ |G.d i j x|) →
        (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
          4*(((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2))*m) +
            3*(A*(D/r^2)/b)*ν.real H := by
  obtain ⟨A,hA,D,hD,all⟩ := law_kinetic_budget
  refine ⟨A,hA,D,hD,?_⟩
  intro S N ν _ z r a t ℓ hr ha ht lh scale core room fit K α b m hK hb χ ξ ρ G w H retain f J dom
  let C := (K^α)^2*(D/r^2)*(2*b)+4*A*(D/ℓ^2)
  have cn : 0≤C := by dsimp [C]; positivity
  have old := all S ν z hr ha ht lh scale core room fit K α b hK hb
  have bound : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤ (∑ i, ∑ j, ∫ x, (G.d i j x)^2 ∂ν) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ij (g : Rep N) : Integrable (fun x => (g x)^2) ν :=
      (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_mono (ij _) (ij _) (fun x => sq_le_sq.mpr (dom i j x))
  have total : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
      3*(C*(∫ x, (w x)^2 ∂ν)+(A*(D/r^2)/b)*ν.real H) := bound.trans old
  have weighted := mul_le_mul_of_nonneg_left retain cn
  change _ ≤ 4*(C*m)+3*(A*(D/r^2)/b)*ν.real H
  linarith only [total,weighted]

/-- The restricted pair gate on a lifted physical collar, with its spatial
support and the admissible lists for preparing replacements at this radius. -/
structure GroundCountGate (S : Lattice) (N : ℕ) (z : Phys) (W r K b : ℝ) where
  hr : 0 < r
  hb : 0 < b
  hW : 1 ≤ W
  ha : 0 < (2*W+2)*r+3*r
  fit : 2*((2*W+2)*r+3*r) < greenInjectivityRadius S
  t : ℝ
  tI : t ∈ Icc ((2*W+2)*r) ((2*W+2)*r+r)
  ht : 2*r < t
  L : Cell → Phys
  mL : Measurable L
  left : ∀ v ∈ closedBall z (2*((2*W+2)*r+3*r)), L (greenProjection S v) = v
  f : Rep N
  J : Derivatives S f
  hf : ∀ x, |f x| ≤ 1
  symm : ∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x
  val : ∀ x, f x = if 2 ≤ taggedCount (radialCoreBall S z t) x then
    gate K (1/4) b (physicalCountProfile S z hr) (physicalCountProfile S z ha)
      (physicalCollarProfile S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) hr ht) x else 0
  deriv_le : ∀ i j x, |J.d i j x| ≤ |(derivatives K (1/4) b (physicalCountProfile S z hr)
    (physicalCountProfile S z ha)
    (physicalCollarProfile S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) hr ht)).d i j x|
  lists : ∀ x, f x ≠ 0 → ∀ {n : ℕ} (e : Fin n ↪ Fin N),
    (∀ i, (x (e i)).1 ∈ radialCoreBall S z t) →
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      (n:ℝ) < 2*b ∧ (n:ℝ) ≤ r/ℓ ∧
        (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n

/-- The retention and kinetic inequalities for the same selected gate. -/
def GroundCountGate.Budget {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : GroundCountGate S N z W r K b) (ν : Measure (SectorConfig N)) (Ak Dk : ℝ) : Prop :=
  let a := (2*W+2)*r+3*r
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  let p := ∫ x, (G.f x)^2 ∂ν
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let H := {x : SectorConfig N | K ≤ taggedCount (radialCoreBall S z r) x ∧
    taggedCount (radialCoreBall S z (2*a)) x ≤ b}
  let tail := {x : SectorConfig N | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
  (3/4)*ν.real H ≤ p+leak ∧
    (∑ i, ∑ j, ∫ x, (G.J.d i j x)^2 ∂ν) ≤
      4*(((K^(1/4:ℝ))^2*(Dk/r^2)*(2*b)+4*Ak*(Dk/ℓ^2))*(p+leak))+3*(Ak*(Dk/r^2)/b)*ν.real tail

/-- The selected multiplier has no more pointwise mass than the full radial gate. -/
theorem GroundCountGate.sq_le_full {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : GroundCountGate S N z W r K b) (x : SectorConfig N) :
    (G.f x)^2 ≤ (gate K (1/4) b (physicalCountProfile S z G.hr) (physicalCountProfile S z G.ha)
      (physicalCollarProfile S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) G.hr G.ht) x)^2 := by
  rw [G.val x]
  split_ifs <;> simp [sq_nonneg]

/-- The selected mass on the low-count core has the same absolute leak bound
for any probability law, in particular for an individual normalized ground eigenket. -/
theorem GroundCountGate.low_count_mass {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : GroundCountGate S N z W r K b) (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (hK : 4 ≤ K) :
    (∫ x in {x : SectorConfig N | taggedCount (radialCoreBall S z (2*r)) x ≤ K/2},
      (G.f x)^2 ∂ν) ≤ Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)) := by
  let ξ := physicalCountProfile S z G.ha
  let ρ := physicalCollarProfile S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) G.hr G.ht
  let g := gate (N := N) K (1/4) b (physicalCountProfile S z G.hr) ξ ρ
  have ir := G.hr
  have wt := G.hW
  have fit := G.fit
  have lower := law_gate_low_count_mass S ν z G.hr (by nlinarith [mul_pos ir (show 0 < W by linarith)])
    K (1/4) b hK ξ ρ
  refine le_trans ?_ lower
  apply integral_mono
  · exact ((G.f.continuous.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)).integrableOn
  · exact ((g.continuous.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)).integrableOn
  · exact G.sq_le_full

/-- Select the common collar and gate using the given law. -/
theorem exists_groundCountGate :
    ∃ Ak ≥ (0:ℝ), ∃ Dk ≥ (0:ℝ), ∀ (S : Lattice) {N : ℕ}
      (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν] (z : Phys) {W r K b : ℝ},
      1 ≤ W → 0 < r → 4 ≤ K → 0 < b → 2*((2*W+2)*r+3*r) < greenInjectivityRadius S →
      ∃ G : GroundCountGate S N z W r K b, G.Budget ν Ak Dk := by
  obtain ⟨Ak, hAk, Dk, hDk, kin⟩ := law_selected_gate_kinetic
  refine ⟨Ak, hAk, Dk, hDk, ?_⟩
  intro S N ν _ z W r K b hW hr hK hb fit
  let lo := (2*W+2)*r
  let a := lo+3*r
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  have low : 2*r < lo := by dsimp only [lo]; nlinarith [mul_pos hr (show 0 < W by linarith)]
  have ha : 0 < a := by dsimp only [a]; linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨event, t, tI, ht, retained⟩ := law_radius_retention S ν z hr ha low (le_refl a) fit K (1/4) b hK0 hb
  have room : t+2*r ≤ a := by dsimp only [a]; linarith [tI.2]
  obtain ⟨L, mL, left, geom⟩ := physical_gate_inside_lists S z hr ha ht room fit K (1/4) b W hb hW
  have width := physical_collar_width hr hb
  have lh : 0 < ℓ := width.1
  have lr : ℓ ≤ r := width.2.1
  let ξ := physicalCountProfile S z ha
  let ρ := physicalCollarProfile S z ℓ hr ht
  let χ := physicalCountProfile S z hr
  let g := gate (N := N) K (1/4) b χ ξ ρ
  obtain ⟨f,J,val,symm,hf,der,loss⟩ := law_pair_chamber_gate (α := 1/4) (b := b)
    S ν z hr ht lh lr (by linarith : 2*r < greenInjectivityRadius S) hK L
    (fun v hv => left v (closedBall_subset_closedBall (by linarith) hv)) ξ ρ
    (fun x success => (geom x success).1)
  let G : GroundCountGate S N z W r K b :=
    { hr, hb, hW, ha, fit, t, tI, ht, L, mL, left, f, J, hf, symm, val, deriv_le := der
      lists := by
        intro x hit n e inside
        have old : g x ≠ 0 := by
          intro h
          apply hit
          change (gate K (1/4) b χ ξ ρ x) = 0 at h
          rw [val x, h, ite_self]
        obtain ⟨h₁, h₂, widths, budget⟩ := (geom x old).2 e inside
        exact ⟨h₁, h₂, fun i => (widths i).1, fun i => (widths i).2, budget⟩ }
  have actual := retained.trans loss
  refine ⟨G, ((mul_le_mul_of_nonneg_left event (by norm_num : (0:ℝ) ≤ 3/4)).trans actual), ?_⟩
  exact kin S ν z hr ha ht lh lr (by linarith) (by linarith) fit K (1/4) b _ hK0 hb actual J der

/-- Prepare the physical chart trials at the already selected radius.
This construction uses the underlying cell's geometric data. -/
theorem groundCountGate_chartTrials (Λ : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
      {z : Phys} {W r K b : ℝ} (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K b),
      PhysicalCountChartTrials Γ.cell G.L z G.t W r (r/(32*(1+b)*(1+∫ s, collarProfile s))) C := by
  obtain ⟨C, hC, prepare⟩ := gibbs_integrated_window_comparison Λ
  refine ⟨C, hC, ?_⟩
  intro M l hl Γ z W r K b G
  let S := Λ.supercell l hl
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  have lh : 0 < ℓ := (physical_collar_width G.hr G.hb).1
  have rt := G.hr
  have rt' := G.ht
  have fit := G.fit
  have inI := G.tI
  have smallT : G.t < greenInjectivityRadius S := by change G.t < greenInjectivityRadius (Λ.supercell l hl); linarith [inI.2]
  intro n m e u hu cap ub E y aᵢ
  have mO := (windowGate_lift S z (by linarith : 0 ≤ G.t) smallT).1
  have mE := measurableSet_directInsideLists S G.L G.mL z G.t W r ℓ (n+2)
  have my i : Measurable (fun b : E => y b i) := by
    have obs : Measurable (fun b : SectorConfig (n+2) => (b i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact (G.mL.comp obs).comp measurable_subtype_coe
  have ma i : Measurable (fun b : E => aᵢ b i) :=
    (continuous_clippedRadius z G.t W r).measurable.comp (my i)
  have gap (b : E) i : ℓ/2 ≤ aᵢ b i := b.property.2.1 i
  have pos (b : E) i : 0 < aᵢ b i := (half_pos lh).trans_le (gap b i)
  have small (b : E) i : aᵢ b i ≤ greenInjectivityRadius S := by
    have bound : aᵢ b i ≤ (G.t-‖y b i-z‖)/2 := min_le_left _ _
    linarith [pos b i,norm_nonneg (y b i-z)]
  have support (b : E) i : tsupport (blobRoot u (aᵢ b i) (y b i)) ⊆ closedBall z G.t :=
    (clippedRoot_support hu (pos b i)).trans (closedBall_subset_closedBall (sub_le_self _ (pos b i).le))
  exact prepare Γ.cell Γ.cell.green_eq e (closedBall z G.t) mO E mE hu ub aᵢ y ma my
    (fun b => finite_window_shape lh (gap b)) small support

/-- Every gated ground eigenvector remains in its original spin sector and
in the physical operator domain. -/
theorem GroundCountGate.gatedKet_domain {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {z : Phys} {W r K b : ℝ}
    (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K b) (n : ℕ) :
    mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ∈ Γ.cell.trace.space (Λ.supercell l hl) ∧
    sectorMemH2 (Λ.supercell l hl) (mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)) := by
  have he : Γ.cell.radialGatedKet G.f G.f.continuous.measurable G.hf n =
      mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (mult_ae _ G.f _).symm
  exact ⟨he ▸ Γ.cell.radialGatedKet_member G.f G.f.continuous.measurable G.hf G.symm n,
    (graph_mult _ G.J _ (Γ.cell.graph n)).choose⟩

/-- Physical per-level replacement budgets on a common selected gate. -/
def GroundCountLevelTrials {Λ : Lattice} (M : NeutralMotif Λ) (W c₂ : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ r > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ L₀ : ℕ,
    ∀ {l : ℕ} {hl : 1 ≤ l}, L₀ ≤ l → ∀ (Γ : GroundCell M l hl) (z : Phys) (K : ℝ),
      4 ≤ K → ∀ G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K (A*K),
      ∀ n, Γ.weight n ≠ 0 →
        Γ.LevelCountReplacement G.f n
          ((c₂*K^2/r - (C₁*K^2/r^2 + C₂*K^(3/2:ℝ))) *
            ‖mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)‖^2 -
            (c₂*K^2/r)*Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)))

/-- Per-level replacements give the entropy-free restricted transfer on the
physical ground configuration law, with absolute kinetic constants. -/
theorem groundRestrictedCountTransfer_of_levelTrials {Λ : Lattice} {M : NeutralMotif Λ} {W c₂ : ℝ}
    (hW : 1 ≤ W) (trials : GroundCountLevelTrials M W c₂) :
    ∃ Ak ≥ (0:ℝ), ∃ Dk ≥ (0:ℝ), GroundRestrictedCountTransfer M W c₂ Ak Dk := by
  obtain ⟨Ak, hAk, Dk, hDk, chooseGate⟩ := exists_groundCountGate
  refine ⟨Ak, hAk, Dk, hDk, ?_⟩
  intro A hA
  obtain ⟨C₁, hC₁, trA⟩ := trials A hA
  refine ⟨C₁, hC₁, ?_⟩
  intro r hr
  obtain ⟨C₂, hC₂, L₀, trR⟩ := trA r hr
  refine ⟨C₂, hC₂, L₀, ?_⟩
  intro l hl big Γ z K hK fit
  obtain ⟨G, retained, kinetic⟩ := chooseGate (Λ.supercell l hl) Γ.configurationLaw z (b := A*K) hW hr hK (by positivity) fit
  refine ⟨G.f, G.J, retained, kinetic, ?_⟩
  let p := ∫ x, (G.f x)^2 ∂Γ.configurationLaw
  let loss := C₁*K^2/r^2 + C₂*K^(3/2:ℝ)
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let kin := ∑ i, ∑ j, ∫ x, (G.J.d i j x)^2 ∂Γ.configurationLaw
  have tr := Γ.count_replacement_transfer G.f G.J G.hf (c₂*K^2/r-loss)
    ((c₂*K^2/r)*leak) (trR big Γ z K hK G)
  change (c₂*K^2/r-loss)*p - c₂*K^2/r*leak ≤ 1/2*kin at tr
  change c₂*K^2*(p-leak)/r - p*loss ≤ 0*Real.negMulLog p + kin/2
  calc _ = (c₂*K^2/r-loss)*p - c₂*K^2/r*leak := by ring
       _ ≤ 1/2*kin := tr
       _ = _ := by ring

/-- The per-level ground trial budgets suffice for the uniform count tail and moment. -/
theorem groundCountExpMoment_of_levelTrials {Λ : Lattice} {M : NeutralMotif Λ} {W c₂ : ℝ}
    (hW : 1 ≤ W) (hc₂ : 0 < c₂) (trials : GroundCountLevelTrials M W c₂) :
    GroundCountExpMoment M := by
  obtain ⟨_, hAk, _, hDk, tr⟩ := groundRestrictedCountTransfer_of_levelTrials hW trials
  exact groundCountExpMoment_of_restricted (by linarith) hc₂ hAk hDk tr

end ThermalCrystals.Ground
