import ThermalCrystals.Ground.G2TopReceiverPromotion
import ThermalCrystals.Ground.G2TopSourceChart

/-! # Changing the observation radius after the critical Taylor action -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative
open private GroundCell.g1_physical_cartesian_coeff_bdd from ThermalCrystals.Ground.G1PhysicalCartesianTaylor

/-- The exact signed lower slots agree at two observation radii.
The fixed-depth paid column and its inverse field factor cancel before
angular summation. No uniform estimate comparing the two fields is used. -/
theorem g2_top_slot_radius {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (hRc : R ≠ c)
    {D δ : ℝ} (hD : 0 < D) (sep : ChartSeparated M c D) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∃ L₀ : ℕ, ∀ (η : NeutralSmear) {ρ : ℝ},
    GreenSmear ρ η.profile → ρ ≤ L/2 →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (Z ζ oB oL : ℝ) (k : ℕ) (a : Fin (2*k+1)) (e : ℕ)
      (ι : Fin (k-e) → Fin 3) (t : ℝ) (y : Phys), y ∈ ball 0 L →
        E.g2TopLowerSlot hN g η c R Z ζ oB δ k a e ι t y =
        E.g2TopLowerSlot hN g η c R Z ζ oL δ k a e ι t y := by
  obtain ⟨L₁,hL₁,L₀,geo⟩ := twoHole_lift_geometry Λ hRc hD (show 0 < δ/2 by positivity)
  let K := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K := norm_nonneg _
  let L := min L₁ (min D (δ / (K+1)))
  have hL : 0 < L := lt_min hL₁ (lt_min hD (by positivity))
  have hLD : L ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hLK : L * (K+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < K+1)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨L,hL,L₀,?_⟩
  intro η ρ hη hρ l hl hl₀ E hN g Z ζ oB oL k a e ι t y hy
  let S := Λ.supercell l hl
  obtain ⟨_,hgeo,_,haxis,_⟩ := geo l hl hl₀ L (min_le_left _ _)
  have ht := half_pos hL
  have hfit : ‖toCoordCLM Λ‖ * (L/2 + ρ) < 2 * (δ/2) := by
    have hle := mul_le_mul_of_nonneg_left (show L/2 + ρ ≤ L by linarith only [hρ]) hK
    change K * (L/2 + ρ) < 2 * (δ/2)
    exact hle.trans_lt (by linarith only [hLK,hL])
  have hclear : L/2 + ρ ≤ D := by linarith only [hρ,hLD]
  have hinj : max (L/2) ρ < greenInjectivityRadius S := by
    obtain ⟨x,hx⟩ := exists_norm_eq Phys ht.le
    have hx0 := norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; exact ht)
    have hmem := (hgeo x 0 hx0 (by rw [hx]; linarith only [hL]) (by simpa using hL)).2.1
    rw [max_eq_left hρ, ← hx]
    exact mem_ball_zero_iff.mp hmem
  have hp : R - c + y ∈ greenOffPole S := by
    change cellPoint S (R - c + y) ≠ 0
    simpa only [sub_zero] using haxis y (mem_ball_zero_iff.mp hy)
  have hPair : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + y) :=
    g.smooth.contDiffAt ((isOpen_greenOffPole S).mem_nhds hp)
  let q := g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) (k-e) ι
  have hq : BddSymbol q := GroundCell.g1_physical_cartesian_coeff_bdd E hN g η hη c R y
    ht hfit sep hclear hinj hPair (k-e) ι
  simp only [GroundCell.g2TopLowerSlot]
  refine congrArg Neg.neg (Finset.sum_congr rfl (fun β _ => ?_))
  let v := Real.exp (twoHoleKappa Z e * t + ζ * ‖y‖) • E.twoHoleHarmonicCoeff hN c R e β t y
  have he := (E.g2_top_factor_cancel η hη c R Z ζ oB hδ q hq v).trans
    (E.g2_top_factor_cancel η hη c R Z ζ oL hδ q hq v).symm
  let coeff := ∫ θ : sphere (0 : Phys) 1, Yk ⟨k,a⟩ θ * peval (monoPoly ι) θ * Yk ⟨e,β⟩ θ ∂sphMeasure
  exact congrArg (coeff • ·) he

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private G2Top.radius_read from ThermalCrystals.Ground.G2TopReceiverPromotion

/-- The T2 and Cartesian estimates can be proved independently, even
with different weak receiver jets for different ordered words. The
physical empty words fix both derivatives on the same open receiver
ball. The costs and the radial interval are unchanged in both directions. -/
theorem g2_top_lower_rows_iff {Λ : Lattice} (M : NeutralMotif Λ)
    (c R : Phys) (hRc : R ≠ c) {D δ : ℝ} (hD : 0 < D)
    (sep : ChartSeparated M c D) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∃ L₀ : ℕ,
    ∀ (r s ε oB oL : ℝ), s ≤ L →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ L/2 →
    ∀ (k : ℕ) (BT BL : Fin k → ℝ) (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (Z ζ : ℝ) (a : Fin (2*k+1)),
    let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let H := Lp K 2 ν
    let slot := fun (o : ℝ) (e : Fin k) (t : ℝ) (y : Phys) => ∑ ι : Fin (k-e.val) → Fin 3,
      E.g2TopLowerSlot hN g η c R Z ζ (o+ρ) δ k a e.val ι t y
    G2Top.LowerRows k r s ε BT BL (slot oL) ↔
      (∀ (e : Fin k) (v : List (Fin 3)), v.length ≤ 2 →
        ∃ (P : List (Fin 3) → ℝ → Phys → K) (u : ℕ → ℝ → H),
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
            IsHilbertSobolevJetOn (ball 0 s) 2 (fun w => P w t) ∧
            ∀ᵐ y ∂ν, P [] t y = slot oB e t y) ∧
          G2TopShellRows e.val (2*k+1) r (BT e) (-ε) u ∧
          ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
            ∀ᵐ y ∂ν, u 0 (Real.log t) y = P v t y) ∧
      (∀ (e : Fin k) (v : List (Fin 3)), v.length ≤ 2 →
        ∃ (Q : List (Fin 3) → PartialWaveSpace e.val → Phys → K)
          (J : List (Fin (2*e.val+3)) → PartialWaveSpace e.val → H),
          (∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
            IsHilbertSobolevJetOn (ball 0 s) 2 (fun w => Q w X) ∧
            ∀ᵐ y ∂ν, Q [] X y = slot oL e ‖X‖ y) ∧
          IsHilbertSobolevJetOn (ball 0 r) (e.val+3) J ∧
          localJetNormSq (ball 0 r) J (e.val+3) ≤ (BL e)^2 ∧
          ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
            ∀ᵐ y ∂ν, J [] X y = Q v X y) := by
  classical
  obtain ⟨L,hL,L₀,changeRadius⟩ := g2_top_slot_radius M c R hRc hD sep hδ
  refine ⟨L,hL,L₀,?_⟩
  intro r s ε oB oL hs η ρ hη hρ k BT BL l hl hl₀ E hN g Z ζ a K ν H slot
  have eq (e : Fin k) (t : ℝ) : slot oB e t =ᵐ[ν] slot oL e t := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact Finset.sum_congr rfl fun ι _ =>
      changeRadius η hη hρ l hl hl₀ E hN g Z ζ (oB+ρ) (oL+ρ) k a e.val ι t y
        (ball_subset_ball hs hy)
  constructor
  · rintro ⟨P,hP,rows⟩
    constructor
    · intro e v hv
      obtain ⟨u,_,hu,base,_⟩ := rows v hv e
      refine ⟨P e,u,?_,hu,base⟩
      filter_upwards [hP e] with t ht htr
      refine ⟨(ht htr).1,?_⟩
      filter_upwards [(ht htr).2,eq e t] with y hy he
      exact hy.trans he.symm
    · intro e v hv
      obtain ⟨_,J,_,_,hJ,cost,base⟩ := rows v hv e
      exact ⟨fun w X => P e w ‖X‖,J,G2Top.radius_read e.val (hP e),hJ,cost,base⟩
  · rintro ⟨shell,lift⟩
    choose P u hP hu hbase using fun e : Fin k => shell e [] (Nat.zero_le _)
    have jet (e : Fin k) : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
        IsHilbertSobolevJetOn (ball 0 s) 2 (fun w => P e w t) ∧
        ∀ᵐ y ∂ν, P e [] t y = slot oL e t y := by
      filter_upwards [hP e] with t ht htr
      refine ⟨(ht htr).1,?_⟩
      filter_upwards [(ht htr).2,eq e t] with y hy he
      exact hy.trans he
    refine ⟨P,jet,?_⟩
    intro v hv e
    obtain ⟨V,U,hV,hU,readU⟩ := shell e v hv
    obtain ⟨Q,J,hQ,hJ,cost,readJ⟩ := lift e v hv
    refine ⟨U,J,hU,?_,hJ,cost,?_⟩
    · filter_upwards [hV,hP e,readU] with t ht hp hread htr
      have same : V [] t =ᵐ[ν] P e [] t := by
        filter_upwards [(ht htr).2,(hp htr).2] with y hy hy'
        exact hy.trans hy'.symm
      have word := g2_top_local_unique (ht htr).1 (hp htr).1 same v hv hv
      filter_upwards [hread htr,word] with y hy hy'
      exact hy.trans hy'
    · filter_upwards [hQ,G2Top.radius_read e.val (jet e),readJ] with X hq hp hread
      have same : Q [] X =ᵐ[ν] P e [] ‖X‖ := by
        filter_upwards [hq.2,hp.2] with y hy hy'
        exact hy.trans hy'.symm
      have word := g2_top_local_unique hq.1 hp.1 same v hv hv
      filter_upwards [hread,word] with y hy hy'
      exact hy.trans hy'

end ThermalCrystals.Ground
