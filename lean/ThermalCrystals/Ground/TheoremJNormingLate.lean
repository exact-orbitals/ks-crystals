import ThermalCrystals.Ground.NormingPhysicalPackage
import ThermalCrystals.Ground.NormingPhysicalLowerPairing

/-!
# Theorem J glue: the physical norming test with the bound `H` chosen after the form

`exists_physical_normingTest_late` is the physical norming package with the bound `H` on the
trace data chosen after the form hole and the form shift `C`; only the field gate `K`, the wave
time `τ` and the test bound `U` depend on `H`. Theorem J's consumer bounds the frozen-form norm
of the masked norming vector through a transfer whose constant depends on `C`, so it needs `H`
after `C`.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

/-- **Physical norming test, bound chosen after the form.** With
with the order `δ₀`, form hole `δ ≤ δ₀`, shift `C`, `l₀`, then the trace bound `H` and the
constants `K, τ, U` depending on it. -/
theorem exists_physical_normingTest_late {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c≠R) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r₁ r₂ a : ℝ) (ha : 0<a)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ, ∀ H : ℝ, 0≤H →
    ∃ K ≥ (1:ℝ), ∃ τ > (0:ℝ), ∃ U ≥ (0:ℝ),
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
        (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let b := a/(l:ℝ)
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C,
    ∀ {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V), O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
    ∀ {I J : Phys → Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V),
    let s := rep S _ (countSmooth S l X Y n)
    let m := rep S _ (patchAmplitude_smooth Γ.cell.green_eq η hI hJ hO hV (n:=n))
    let f := normingPhysicalPair s m
    ∀ (w : ColumnSpace' S n) (z : Q.Carrier),
    let u := twoHoleSmoothMask S n X Y (2*b) w
    let v := twoHoleColumnMult S (normingFieldGate f K) u
    Q.evaluation z=u → ε/2≤‖u‖ → ‖z‖≤H → ‖twoHoleSmoothMask S n X Y (b/2) w‖≤H →
    ‖twoHoleColumnMult S (s+m) u‖≤H → Nonempty (PhysicalNormingTest Q b K τ ε U f v w) := by
  obtain ⟨D,hD,d,hd,δ₀,hδ₀,model⟩ := exists_physical_normingWave_detection M hne η hη r₁ r₂ a ha
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨C,hC,l₀,forms⟩ := model δ hδ small
  refine ⟨C,hC,l₀,?_⟩
  intro H hH
  let K := max 1 (4*H/ε)
  have hK : 1≤K := le_max_left ..
  have hk : 0<K := zero_lt_one.trans_le hK
  have sk := (div_le_iff₀ hε).mp (le_max_right 1 (4*H/ε))
  have sq := pow_le_pow_left₀ (by positivity : 0≤4*H) sk 2
  have cap : H^2/K^2≤ε^2/16 := by
    apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
    change (4*H)^2≤(K*ε)^2 at sq
    nlinarith only [sq]
  let τ := min (Real.sqrt 2*d) ((ε^2/16)/(1+D*H^2))
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have reach : τ≤Real.sqrt 2*d := min_le_left ..
  have tm := (le_div_iff₀ (by positivity : 0<1+D*H^2)).mp (min_le_right (Real.sqrt 2*d) ((ε^2/16)/(1+D*H^2)))
  have time : τ*D*H^2≤ε^2/16 := by
    change τ*(1+D*H^2)≤_ at tm
    linarith only [tm,hτ]
  obtain ⟨B,hB,graph⟩ := normingWave_uniform_graph hτ
  refine ⟨K,hK,τ,hτ,B*H,mul_nonneg hB hH,?_⟩
  intro l hl large Γ n hN gr S X Y b
  obtain ⟨Q,est⟩ := forms l hl large Γ hN gr
  refine ⟨Q,?_⟩
  intro O V hO hV Oc VR I J hI hJ s m f w z u v hz detect form pad moment
  obtain ⟨pair0,supp⟩ := est hO hV Oc VR hI hJ K τ hK hτ reach w z hz
  have pair : ε^2/8≤(inner ℂ (normingWavePower Q.evaluation τ 0 v) w).re := by
    have hmass := pow_le_pow_left₀ (by positivity : 0≤ε/2) detect 2
    have joint := normingColumn_joint_moment s m u
      (fun q => zero_le_one.trans (one_le_twoHoleCountMajorant ..)) (fun q => Real.sqrt_nonneg _)
    have momentSq := joint.trans (pow_le_pow_left₀ (norm_nonneg _) moment 2)
    have hc := (div_le_div_of_nonneg_right momentSq (sq_nonneg K)).trans cap
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul form pad (norm_nonneg _) hH) (mul_nonneg hτ.le hD)
    change τ*D*(‖z‖*‖twoHoleSmoothMask S n X Y (b/2) w‖) ≤ τ*D*(H*H) at hp
    change ‖u‖^2 - (‖twoHoleColumnMult S s u‖^2+‖twoHoleColumnMult S m u‖^2)/K^2
      - τ*D*‖z‖*‖twoHoleSmoothMask S n X Y (b/2) w‖≤(inner ℂ (normingWavePower Q.evaluation τ 0 v) w).re
      at pair0
    nlinarith only [pair0,hc,hp,hmass,time]
  obtain ⟨x,y,hx,hy,rep,bound⟩ := graph Q.evaluation Q.contractive v
  have hu : ‖u‖≤H := by
    rw [←hz]
    exact ((Q.evaluation.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) Q.contractive)).trans form
  have hv : ‖v‖≤‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [twoHoleColumnMult_ae (normingFieldGate f K) u] with p he
    change v p=_ at he
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (normingFieldGate_range f K _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (normingFieldGate_range f K _).2
  have hb : 0<b := div_pos ha (by exact_mod_cast (show 0<l by omega))
  refine ⟨⟨x,y,hx,hy,rep,bound.trans (mul_le_mul_of_nonneg_left (hv.trans hu) hB),?_,?_⟩⟩
  · rw [hx]; exact pair
  · rw [hx,hy]
    filter_upwards [supp] with p hp nz
    have ok : ¬(twoHoleSymbol X Y b n p=0 ∨ 8*K^2≤normingJointSquare f p.2.2.2) := by
      intro bad
      obtain ⟨h0,h1⟩ := hp bad
      exact nz.elim (fun h => h h0) (fun h => h h1)
    have geo := (twoHoleSymbol_mem X Y b n p).resolve_left (fun h => ok (.inl h))
    exact ⟨geo,lt_of_not_ge (fun h => ok (.inr h)),twoHole_strict_plateau hb p geo⟩

end ThermalCrystals.Ground
