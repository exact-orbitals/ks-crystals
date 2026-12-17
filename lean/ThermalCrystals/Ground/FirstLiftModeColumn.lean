import ThermalCrystals.Ground.FirstLiftCutColumn
import ThermalCrystals.Ground.FirstLiftSeedRows
import ThermalCrystals.Ground.FirstLiftMixedSource
import ThermalCrystals.Ground.FirstLiftFineGraphMode
import ThermalCrystals.Ground.TwoHoleTailReduction

/-! # The twice differentiated receiver mode on the physical field plateau -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic ColumnEngine AxisBootstrap LiftRegularity
open private firstLift_gauged_sphere from ThermalCrystals.Ground.FirstLiftFineGraphMode
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {Z ζ : ℝ}
    {ε δ r₂ s₂ o ρ Csh C r : ℝ} {η : NeutralSmear}
local notation "S" => Λ.supercell l hl
local notation "K₀" => ColumnSpace' S (M.q*l^3-2)

/-- At angular threshold zero the unprojected tail is the entire
gauged mode input. Select one family before either receiver letter. -/
private theorem firstLift_mode_physical {m : ℕ}
    (cell : TwoHoleTailCell M c R Z ζ m (m+1) 1 ε δ r₂ s₂ o η ρ Csh C l hl E hn)
    (hC : 0 ≤ C) (he : ε < 1/2) (hr : 0 < r) (rr : r ≤ r₂) (rs : r ≤ s₂)
    (idx : ℕ) (depth : idx ≤ 4) (p q : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let J := E.twoHoleDepthSmoothMask c R δ idx
    let W := E.twoHoleWeightMul η c R Z ζ (o+ρ) p q
    ∃ u h : List (Fin 3) → Phys × Phys → K₀,
      (u [] =ᵐ[volume.restrict (ball 0 r)] fun z => J (W (E.twoHoleGaugedColumn hn c R ζ z))) ∧
      (∀ t : ℝ, 0 < t → t ≤ r/2 →
        MemLp (u []) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) r))) ∧
      (∀ (g : GreenLocalRepresentative S E.cell.green) (C₀ : ℝ)
          (P : E.NormingExteriorForm (n := M.q*l^3-2) (by omega) g (cellPoint S c)
            (cellPoint S R) ((δ/2)/(l:ℝ)) C₀), ∀ w : List (Fin 3), w.length ≤ 2 →
        ∃ f : Phys × Phys → P.Carrier, MemLp f 2 (volume.restrict (ball 0 (r/2))) ∧
          (fun z => P.evaluation (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] u w) ∧
      ∀ w : List (Fin 3), w.length < 2 → ∀ i : Fin 3,
        FirstLiftMixedSource r r ε (2^w.length*C) i (u w) (u (i::w)) (h (i::w)) := by
  intro J W
  obtain ⟨_,Q,rows,_⟩ := cell
  obtain ⟨u,v,base,evalRow,chain,jet,_,mass⟩ :=
    rows 0 (Nat.zero_le _) idx depth p q hp hp' hq hq'
  have sx : ball (0 : Phys) r ⊆ ball 0 r₂ := ball_subset_ball rr
  have sy : ball (0 : Phys) r ⊆ ball 0 s₂ := ball_subset_ball rs
  have cap (σ : List ConormalGenerator) (w : List (Fin 3))
      (hσ : σ.length ≤ 1) (hw : w.length ≤ 2) (t : ℝ) (ht : 0 < t) (ht' : t ≤ r/2) :
      let A := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) r
      MemLp (u σ w) 2 (volume.restrict A) ∧
        t ^ (-(3:ℝ)) * (∫ z in A, ‖u σ w z‖^2) ≤ (C*t^(-ε))^2 := by
    intro A
    let B := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s₂
    have sub : A ⊆ B := fun z hz => ⟨hz.1, sy hz.2⟩
    obtain ⟨hu,hv,bound⟩ := mass σ w (hσ.trans (Nat.succ_le_succ (Nat.zero_le m)))
      hw t ht (ht'.trans (by linarith))
    refine ⟨hu.mono_measure (Measure.restrict_mono sub le_rfl),?_⟩
    have hi := hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hq := (hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (t^2)
    have red : (∫ z in A, ‖u σ w z‖^2) ≤ ∫ z in B, ‖u σ w z‖^2 :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ sub)
    have dom := integral_mono hi (hi.add hq) fun z =>
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [Nat.cast_zero, zero_sub] at bound
    exact (mul_le_mul_of_nonneg_left (red.trans dom) (Real.rpow_nonneg ht.le _)).trans bound
  refine ⟨u [],u [.dilation],?_,fun t ht ht' =>
    (cap [] [] (by simp) (by simp) t ht ht').1,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae base,ae_restrict_mem measurableSet_ball] with z e hz
    have hx := sx (mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)))
    have hy := sy (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)))
    rw [e hx hy]
    have zero : E.twoHoleGaugedAngularTail hn c R ζ 0 z = E.twoHoleGaugedColumn hn c R ζ z := by
      simp only [twoHoleGaugedAngularTail,twoHoleAngularTail,Finset.range_zero,
        Finset.sum_empty,sub_zero,twoHoleGaugedColumn]
    rw [zero]
    <;> rfl
  · intro g C₀ P w hw
    refine firstLift_seed_row Q P (A := C) hr he rr rs (u [] w) (v [] w)
      (evalRow [] w (by simp) hw) ?_
    intro t ht ht'
    simpa only [Nat.cast_zero,zero_sub,g1RungTwoAnnulus] using mass [] w (by simp) hw t ht ht'
  intro w hw i t ht ht' O Y μ
  have len : (i::w).length ≤ 2 := by
    simp only [List.length_cons]
    omega
  obtain ⟨mf,bf⟩ := cap [] (i::w) (by simp) len t ht ht'
  obtain ⟨mg,bg⟩ := cap [.dilation] (i::w) (by simp) len t ht ht'
  have wide : C ≤ 2^w.length*C :=
    le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num))
  have cost (a : ℝ) (ha : 1 ≤ a) : (C*t^(-ε))^2 ≤ ((a*(2^w.length*C))*t^(-ε))^2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_mul_of_nonneg_right
      (wide.trans (le_mul_of_one_le_left (hC.trans wide) ha)) (Real.rpow_nonneg ht.le _)
  refine ⟨⟨mf,bf.trans (cost 2 (by norm_num))⟩,⟨mg,bg.trans (cost 4 (by norm_num))⟩,?_,?_⟩
  · have sub : O ⊆ ball (0 : Phys) r₂ \ {0} := by
      rintro x ⟨lo,hi⟩
      refine ⟨sx (mem_ball_zero_iff.mpr (hi.trans_le (by linarith))),?_⟩
      intro eq
      have e : x = 0 := eq
      rw [e,norm_zero] at lo
      linarith
    filter_upwards [ae_mono (Measure.restrict_mono sy le_rfl)
      (chain (i::w) len [] .dilation (by simp))] with y hy
    intro ψ hd hc hs
    exact hy ψ hd hc (hs.trans sub)
  · have sub : O ⊆ ball (0 : Phys) r₂ := fun x hx =>
      sx (mem_ball_zero_iff.mpr (hx.2.trans_le (by linarith)))
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (jet [] (by simp))] with x hx
    intro ψ hd hc hs
    exact firstLift_receiver_axis hx w hw i ψ hd hc (hs.trans sy)

/-- The same tail cell supplies the wider IMS row at (3,1,1/2)
and the kinetic potential row at (2,2,0). The choice of depth and
weight is made before the receiver letters. -/
theorem firstLift_ordered_mode_form {m : ℕ}
    (cell : TwoHoleTailCell M c R Z ζ m (m+1) 1 ε δ r₂ s₂ o η ρ Csh C l hl E hn)
    (hC : 0 ≤ C) (he : ε < 1/2) (hr : 0 < r) (rr : r ≤ r₂) (rs : r ≤ s₂)
    (fit : ‖toCoordCLM S‖ * r < 1/2) (d : ℕ) (a : Fin (2*d+1))
    (idx : ℕ) (depth : idx ≤ 4) (p q : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let J := E.twoHoleDepthSmoothMask c R δ idx
    let W := E.twoHoleWeightMul η c R Z ζ (o+ρ) p q
    let κ := twoHoleKappa Z d
    ∃ V : List (Fin 3) → PartialWaveSpace d × Phys → K₀,
      (V [] =ᵐ[volume.restrict (ball 0 r)] fun z =>
        J (W (E.twoHoleLiftedMode hn c R Z ζ d a z))) ∧
      FirstLiftOrdered d r r ε κ C V ∧
      ∀ (g : GreenLocalRepresentative S E.cell.green) (C₀ : ℝ)
          (P : E.NormingExteriorForm (n := M.q*l^3-2) (by omega) g (cellPoint S c)
            (cellPoint S R) ((δ/2)/(l:ℝ)) C₀), ∀ w : List (Fin 3), w.length ≤ 2 →
        ∃ f : PartialWaveSpace d × Phys → P.Carrier, MemLp f 2 (volume.restrict (ball 0 (r/2))) ∧
          (fun z => P.evaluation (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V w := by
  intro J W κ
  obtain ⟨u,h,base,root,forms,rows⟩ := E.firstLift_mode_physical cell hC he hr rr rs idx depth p q
    hp hp' hq hq'
  let V (w : List (Fin 3)) (z : PartialWaveSpace d × Phys) :=
    cuspGauge κ z.1 • degreeLift d a (u w) z
  have ordered : FirstLiftOrdered d r r ε κ C V :=
    firstLift_ordered_source hr he u h root rows d a κ
  refine ⟨V,?_,ordered,?_⟩
  · let L := J.comp W
    have read : u [] =ᵐ[volume.restrict (ball (0 : Phys × Phys) r)]
        fun z => L (E.twoHoleGaugedColumn hn c R ζ z) := base
    filter_upwards [degreeLift_congr_ae_ball (d := d) a read,
      ae_restrict_of_ae (E.ae_integrable_sphere_chartColumn hn c R d fit),
      ae_restrict_mem measurableSet_ball] with z eq sphere hz
    have h0 := mem_ball_zero_iff.mp hz
    have hi := (sphere ((norm_fst_le z).trans_lt h0) ((norm_snd_le z).trans_lt h0)).2
    exact (congrArg (fun v : K₀ => cuspGauge κ z.1 • v) eq).trans
      (firstLift_gauged_sphere E hn c R Z ζ d a L z hi)
  · intro g C₀ P w hw
    obtain ⟨f,mf,read⟩ := forms g C₀ P w hw
    exact firstLift_seed_projection P.evaluation mf read d a κ

end ThermalCrystals.Ground.GroundCell
