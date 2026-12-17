import ThermalCrystals.Ground.ShortChartFit
import ThermalCrystals.Ground.AuxTests
import ThermalCrystals.Ground.AuxBand
import ThermalCrystals.Ground.AuxNine
import ThermalCrystals.Ground.ShortTaylorTest
import ThermalCrystals.Ground.TheoremJBSourceCoeff
import ThermalCrystals.Ground.TheoremJBSourceLiftAE
import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.TheoremJRadialTransfer

/-! Taylor expansion on the support of an auxiliary test at every retained degree. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ENNReal Nat ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic
namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The same measurable support carries the chosen nonzero test, the
Taylor coefficient identities and the bound on the first omitted power. -/
theorem supported_B {green : T.TestGreen} {η : NeutralSmear} {r s K : ℝ}
    {j : ℕ} {x : T.TestColumn j}
    (supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → T.auxPlateau η r s K j p)
    (nz : x ≠ 0) (hs : 0 < s)
    (d : ℕ) (b : Fin (2*d+1)) (m : ℕ) {L Cm CL : ℝ}
    (fit : ‖toCoordCLM S(j)‖ * L < 1/2)
    (proj : ∀ v ∈ ball (0 : Phys) L, ‖greenProjection S(j) v‖ ≤ s/(T.seq.size j : ℝ))
    (γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ)
    (hγ : ∀ t ι, BddSymbol (fun p : ColumnIndex' N(j) => γ t ι p.2.2.2)) :
    let E := T.seq.ensemble j
    let X := cellPoint S(j) c
    let Y := cellPoint S(j) R
    let good := T.auxPlateau η r s K j
    let u := fun (q : SectorConfig N(j)) (v : Phys) =>
      twoHoleOneTagIncrement M (T.seq.size j) (T.seq.size_pos j) (green j) X v q
    let P := fun y => pairTaylorFn (S(j).lift (green j).value) (R - c + y)
    let f := fun y v => E.firstTagSymbol (T.two j) (green j) c R s v y
    let rem := fun y v (p : ColumnIndex' N(j)) => f y v p -
      ∑ t ∈ Finset.range (m+1), ∑ ι : Fin t → Fin 3,
        ((t ! : ℝ)⁻¹ * ∏ i, v (ι i)) * symbolCoeff Cm γ (P y) t ι p
    (∀ p, good p →
      ContDiffOn ℝ (m+1) (u p.2.2.2) (ball 0 L) ∧
      (∀ v ∈ ball (0 : Phys) L, ‖iteratedFDeriv ℝ (m+1) (u p.2.2.2) v‖ ≤ Cm) ∧
      (∀ t, 1 ≤ t → t ≤ m → ∀ ι : Fin t → Fin 3,
        iteratedFDeriv ℝ t (u p.2.2.2) 0 (unitVecs ι) = Cm * γ t ι p.2.2.2)) →
    (∀ y : Phys, ‖y‖ < L → ContDiffOn ℝ (m+1) (P y) (ball 0 L) ∧
      ∀ v ∈ ball (0 : Phys) L, ‖iteratedFDeriv ℝ (m+1) (P y) v‖ ≤ CL) →
    ∃ G : Set (ColumnIndex' N(j)), MeasurableSet G ∧ (∀ p ∈ G, good p) ∧
      (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → p ∈ G) ∧
      (∀ y v : Phys, ‖y‖ < L → ‖v‖ < L → BddSymbol (G.indicator (rem y v)) ∧
        ∀ p ∈ G, |rem y v p| ≤ (Cm+CL)*‖v‖^(m+1)) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
        E.twoHoleTestedBSource (T.two j) (green j) c R s d b x z =
          (∑ t ∈ Finset.range (m+1), ∑ ι : Fin t → Fin 3,
            ∑ e ∈ Finset.range (t+d+1), ∑ i : Fin (2*e+1),
            (((t ! : ℝ)⁻¹ * theoremJ_coupling d b ι e i * ‖z.1‖^(t+e-d) : ℝ) : ℂ) *
              coeffTerm x Cm γ (fun t ι => iteratedFDeriv ℝ t (P z.2) 0 (unitVecs ι)) t ι
                (E.twoHoleHarmonicCoeff (T.two j) c R e i ‖z.1‖ z.2)) +
          remTerm d b ‖z.1‖ x (fun v => E.twoHoleChartColumn (T.two j) c R (v,z.2))
            G (rem z.2) := by
  intro E X Y good u P f rem hu hp
  obtain ⟨G,hG,hg,carry⟩ := exists_measurable_support (Lp.stronglyMeasurable x).measurable supp
  have nonempty : G.Nonempty := by
    by_contra nope
    apply nz
    apply Lp.ext
    filter_upwards [carry,Lp.coeFn_zero ℂ 2 (columnMeasure' S(j) N(j))] with p hc hz
    exact (show x p = 0 by by_contra hn; exact nope ⟨p,hc hn⟩).trans hz.symm
  obtain ⟨p₀,h₀⟩ := nonempty
  have far : ∀ p ∈ G, p ∈ twoHoleSupport X Y (s/(T.seq.size j : ℝ)) N(j) := by
    intro p h
    have sharp : p ∈ twoHoleSupport X Y (16*s/(T.seq.size j : ℝ)) N(j) := by
      by_contra hn
      have eq : twoHoleSymbol X Y (16*s/(T.seq.size j : ℝ)) N(j) p = 1 := (hg p h).1
      simp [twoHoleSymbol, Set.indicator_of_notMem hn] at eq
    have le : s/(T.seq.size j : ℝ) ≤ 16*s/(T.seq.size j : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have le' := mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)
    exact fun i => ⟨le'.trans (sharp i).1,le'.trans (sharp i).2⟩
  have sym : ∀ y, ∀ v ∈ ball (0 : Phys) L, BddSymbol (f y v) :=
    fun y v hv => E.firstTagSymbol_bdd (T.two j) (green j) c R hs p₀.2.2.2 (proj v hv) y
  have split : ∀ y, ∀ p ∈ G, ∀ v ∈ ball (0 : Phys) L, f y v p = u p.2.2.2 v + P y v := by
    intro y p h v _
    simp only [f,P,u,X,GroundCell.firstTagSymbol]
    rw [indicator_of_mem (far p h), E.twoHoleFirstTagIncrement_eq_bSource, firstTag_pair_eq]
  refine ⟨G,hG,hg,carry,?_,?_⟩
  · intro y v hy hv
    have hv' := mem_ball_zero_iff.mpr hv
    have bound : ∀ p ∈ G, |rem y v p| ≤ (Cm+CL)*‖v‖^(m+1) := by
      intro p h
      exact symbol_taylor_rem_le (G := G) (ρ := L) (u := u) (γ := γ) (Cm := Cm)
        (N := m) (f := f y) (P := P y) (Cu := Cm) (CP := CL)
        (split y) (fun q hq => (hu q (hg q hq)).1) (fun q hq => (hu q (hg q hq)).2.1)
        (fun q _ => twoHoleOneTagIncrement_zero' M _ _ (green j) X _)
        (fun q hq => (hu q (hg q hq)).2.2) (hp y hy).1 (hp y hy).2
        (pairTaylorFn_zero _ _) h hv'
    have meas : Measurable (rem y v) := by
      refine (sym y v hv').meas.sub (Finset.measurable_sum _ fun t _ =>
        Finset.measurable_sum _ fun ι _ => ?_)
      exact (bddSymbol_symbolCoeff Cm γ (P y) t ι (hγ t ι)).meas.const_mul _
    refine ⟨⟨meas.indicator hG,max ((Cm+CL)*‖v‖^(m+1)) 0,fun p => ?_⟩,bound⟩
    by_cases h : p ∈ G
    · rw [indicator_of_mem h]; exact (bound p h).trans (le_max_left _ _)
    · rw [indicator_of_notMem h, abs_zero]; exact le_max_right _ _
  · rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [E.ae_integrable_sphere_chartColumn (T.two j) c R d fit] with z hz hzb
    rw [mem_ball_zero_iff] at hzb
    have h₁ := (norm_fst_le z).trans_lt hzb
    have h₂ := (norm_snd_le z).trans_lt hzb
    obtain ⟨positive,hi⟩ := hz h₁ h₂
    have hpair : ContinuousOn (fun v => twoHoleSelectedPairIncrement (green j) X Y v z.2)
        (ball 0 L) := by
      refine ((hp z.2 h₂).1.continuousOn.add
        (continuousOn_const (c := twoHoleSelectedPairIncrement (green j) X Y 0 z.2))).congr ?_
      intro v _
      exact (sub_eq_iff_eq_add.mp (firstTag_pair_eq (green j) c R v z.2))
    have hc := E.continuousOn_twoHoleBMultiplier_bSource (T.two j) (green j) c R hs
      p₀.2.2.2 (fun i => (far p₀ h₀ i).1) proj z.2
      (hu p₀ (hg p₀ h₀)).1.continuousOn hpair
    have ballω : ∀ w : sphere (0 : Phys) 1, ‖z.1‖ • (w : Phys) ∈ ball (0 : Phys) L := by
      intro w
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg positive.le,norm_eq_of_mem_sphere w,mul_one]
      exact h₁
    have radial : Continuous fun w : sphere (0 : Phys) 1 => ‖z.1‖ • (w : Phys) :=
      by fun_prop
    exact tested_angCoeff_expand_coeff (S := S(j)) (n := N(j)) (Θ := x) d b positive
      (fun v => E.twoHoleChartColumn (T.two j) c R (v,z.2)) hi (f z.2)
      (fun w => sym z.2 _ (ballω w))
      (hc.comp_continuous radial ballω)
      hG carry m Cm γ (P z.2) hγ

set_option maxHeartbeats 450000 in
/-- Choose the bounded gates once on each cell. The same family works for
all columns, chart radii and degrees, including cells where the test vanishes. -/
theorem aux_expand (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ →
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ Cm ≥ (0 : ℝ), ∀ green : T.TestGreen,
    ∃ γ : ∀ j t, (Fin t → Fin 3) → SectorConfig N(j) → ℝ,
      (∀ᶠ j in atTop, ∀ t ι, BddSymbol (fun p : ColumnIndex' N(j) => γ j t ι p.2.2.2) ∧
        ∀ q, |γ j t ι q| ≤ 1) ∧
      ∀ {L : ℝ}, 0 < L → L ≤ a → ∀ d ≤ T.q, ∀ b : Fin (2*d+1),
      ∃ H ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ {U : ℝ} {x : T.TestColumn j},
        T.axisTest s U j x →
        (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → T.auxPlateau η r s K j p) →
        ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), 0 < ‖z.1‖ ∧
          ∀ D ≥ (0 : ℝ), (∫⁻ dir : sphere (0 : Phys) 1, ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble j).twoHoleChartColumn (T.two j) c R
              (‖z.1‖ • (dir : Phys),z.2))‖ₑ ∂sphMeasure) ≤ ENNReal.ofReal D →
          ‖(T.seq.ensemble j).twoHoleTestedBSource (T.two j) (green j) c R s d b x z -
            T.auxModes green j x Cm (γ j) d b (T.q+8) z‖ ≤ H * U * D * ‖z.1‖^9 := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair (T.q+8) 0
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨m,hm,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  obtain ⟨a,ha,CL,hCL,chart⟩ := T.expansion_chart hs (T.q+8)
  refine ⟨min 1 (min m a),lt_min one_pos (lt_min hm ha),t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K
  obtain ⟨J,Cm,hCm,spec⟩ := atScale η hη ht r hr cut (3*K)
  refine ⟨Cm,hCm,?_⟩
  intro green
  have pick (j t : ℕ) (ι : Fin t → Fin 3) :
      ∃ g : Rep N(j), (∀ q, |g q| ≤ 1) ∧
        (J ≤ T.seq.size j → 1 ≤ t → t ≤ T.q+8 → ∀ p, T.auxPlateau η r s K j p →
          T.lowerCoeff green j t ι p.2.2.2 = Cm * g p.2.2.2) := by
    by_cases h : J ≤ T.seq.size j ∧ 1 ≤ t ∧ t ≤ T.q+8
    · obtain ⟨g,_,bound,_,_,agree⟩ :=
        (spec _ h.1 (T.seq.size_pos j) (T.seq.ensemble j) (green j)).2.1 t h.2.1 h.2.2 ι
      exact ⟨g,bound,fun _ _ _ => agree⟩
    · exact ⟨0,fun q => by simp,fun hj ht le => (h ⟨hj,ht,le⟩).elim⟩
  choose gates bound agree using pick
  let γ := fun j t (ι : Fin t → Fin 3) (q : SectorConfig N(j)) => gates j t ι q
  have hγ (j t : ℕ) (ι : Fin t → Fin 3) :
      BddSymbol (fun p : ColumnIndex' N(j) => γ j t ι p.2.2.2) :=
    ⟨(gates j t ι).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)),1,
      fun p => bound j t ι p.2.2.2⟩
  refine ⟨γ,Eventually.of_forall fun j t ι => ⟨hγ j t ι,bound j t ι⟩,?_⟩
  intro L hL le d hd b
  obtain ⟨one,smallM,smallA⟩ : L ≤ 1 ∧ L ≤ m ∧ L ≤ a := by
    simpa only [le_min_iff] using le
  obtain ⟨Y,hY,nine⟩ := T.aux_nine hd b
  have hA := add_nonneg hCm hCL
  refine ⟨Y * (Cm+CL),mul_nonneg hY hA,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J,chart] with j hj hc
  intro U x test supp
  obtain ⟨fit,proj,hp⟩ := hc green L hL smallA
  let E := T.seq.ensemble j
  have pos : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), 0 < ‖z.1‖ := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [E.ae_integrable_sphere_chartColumn (T.two j) c R d fit] with z hz mem
    exact (hz ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem))
      ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))).1
  by_cases nz : x = 0
  · subst x
    filter_upwards [pos] with z hz
    refine ⟨hz,?_⟩
    intro D hD _
    have hU := (norm_nonneg _).trans test.1
    have null : T.auxModes green j 0 Cm (γ j) d b (T.q+8) z = 0 := by
      simp [auxModes,coeffTerm]
    rw [null,sub_zero]
    simp only [GroundCell.twoHoleTestedBSource,inner_zero_left,norm_zero]
    positivity
  have smooth := (spec _ hj (T.seq.size_pos j) E (green j)).1
  obtain ⟨G,_,_,_,remBound,expand⟩ :=
    T.supported_B (green := green) (Cm := Cm) (CL := CL) supp nz hs d b (T.q+8)
      fit proj (γ j) (hγ j) (by
        intro p h
        obtain ⟨sm,_,der,_⟩ := smooth p h
        exact ⟨sm.mono (ball_subset_ball smallM),
          fun v hv => der _ le_rfl v (ball_subset_ball smallM hv),
          fun t ht up ι => agree j t ι hj ht up p h⟩) hp
  let P := fun y => pairTaylorFn (S(j).lift (green j).value) (R-c+y)
  let rem := fun y v (p : ColumnIndex' N(j)) =>
    E.firstTagSymbol (T.two j) (green j) c R s v y p -
      ∑ t ∈ Finset.range (T.q+8+1), ∑ ι : Fin t → Fin 3,
        ((t ! : ℝ)⁻¹ * ∏ i, v (ι i)) * symbolCoeff Cm (γ j) (P y) t ι p
  filter_upwards [pos,expand,ae_restrict_mem measurableSet_ball] with z hz hex mem
  refine ⟨hz,?_⟩
  intro D hD column
  have split : E.twoHoleTestedBSource (T.two j) (green j) c R s d b x z =
      T.auxModes green j x Cm (γ j) d b (T.q+8) z +
        remTerm d b ‖z.1‖ x (fun v => E.twoHoleChartColumn (T.two j) c R (v,z.2))
          G (rem z.2) := hex
  rw [split,add_sub_cancel_left]
  exact nine (G := G) (rem := rem) one test hA hD remBound z mem column

end CFinalGDRetained
end ThermalCrystals.Ground
