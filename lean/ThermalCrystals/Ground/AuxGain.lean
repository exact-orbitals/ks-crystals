import ThermalCrystals.Ground.DefectWeak
import ThermalCrystals.Ground.TheoremJRows34

/-! Auxiliary forcing needs a size bound and a bound on its odd part.
The same convex combinations act on both members of each reflected pair. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private hull_representative hull_point_bound from ThermalCrystals.Ground.ShortCap

variable {d : ℕ} {L Z ζ : ℝ}

def AuxGain (L : ℝ) (f : ℕ → Chart d → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ ok : Chart d → Prop,
    (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : Chart d), ok z → ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ‖f n z‖ ≤ C * ‖radius z ^ (3/2 : ℝ)‖ + δ ∧
      ‖f n z - f n (z.1, -z.2)‖ ≤ ε * ‖radius z ^ (2 : ℝ)‖ + δ

private def flipY (z : Chart d) : Chart d := (z.1, -z.2)

private theorem flipY_preserves :
    MeasurePreserving (flipY (d := d)) volume volume :=
  (MeasurePreserving.id (volume : Measure (Dim (2*d+1)))).prod
    (Measure.measurePreserving_neg (volume : Measure (Dim 1)))

private theorem hull_diff_bound {α : Type*} {f : ℕ → α → ℂ} {n : ℕ}
    {w : α → ℂ} (hw : w ∈ convexHull ℝ (f '' Set.Ici n)) {z z' : α} {B : ℝ}
    (bound : ∀ j ≥ n, ‖f j z - f j z'‖ ≤ B) : ‖w z - w z'‖ ≤ B := by
  refine (mem_convexHull_iff.mp hw) {u : α → ℂ | ‖u z - u z'‖ ≤ B} ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact bound j hj
  · intro u hu v hv a b ha hb hab
    change ‖(a • u z + b • v z) - (a • u z' + b • v z')‖ ≤ B
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul])

private theorem aux_cap (f : ℕ → Chart d → ℂ)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)))
    {y : ℕ → Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    {v : Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    (tail : ∀ n, y n ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n))
    (lim : Tendsto y atTop (𝓝 v)) (cap : AuxGain L f) :
    ∃ g : Chart d → ℂ, Measurable g ∧ g =ᵐ[volume.restrict (ball 0 L)] v ∧
      (g =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)) ∧
      ((fun z => g z - g (flipY z)) =o[𝓝 0] fun z => radius z ^ (2 : ℝ)) := by
  classical
  choose w hw eq using fun n => hull_representative f hf (tail n)
  obtain ⟨φ,hφ,pt⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  obtain ⟨C,hC,ok,hok,cap⟩ := cap
  let μ := volume.restrict (ball (0 : Chart d) L)
  let good := fun z : Chart d => ok z ∧ Tendsto (fun i => w (φ i) z) atTop (𝓝 (v z))
  have full : ∀ᵐ z ∂μ, good z := by
    filter_upwards [hok,pt,ae_all_iff.mpr eq] with z ho hz he
    exact ⟨ho,hz.congr fun i => he (φ i)⟩
  obtain ⟨N,sub,mN,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp full)
  let A := {z : Chart d | z ∉ N ∧ flipY z ∉ N}
  have mA : MeasurableSet A := mN.compl.inter
    ((flipY_preserves (d := d)).measurable mN.compl)
  have allA : ∀ᵐ z ∂μ, z ∈ A := by
    have hn := measure_eq_zero_iff_ae_notMem.mp hN
    have ho := (ae_restrict_iff' measurableSet_ball).mp hn
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [ho, (flipY_preserves (d := d)).quasiMeasurePreserving.ae ho] with z hz hr h
    exact ⟨hz h, hr (by simpa only [flipY, mem_ball_zero_iff, Prod.norm_def, norm_neg] using h)⟩
  have symm (z : Chart d) : flipY z ∈ A ↔ z ∈ A := by
    have invol : flipY (flipY z) = z := by simp only [flipY,neg_neg]
    change (flipY z ∉ N ∧ flipY (flipY z) ∉ N) ↔ (z ∉ N ∧ flipY z ∉ N)
    rw [invol,and_comm]
  have okN {z : Chart d} (hz : z ∉ N) : good z := by
    by_contra bad
    exact hz (sub bad)
  let g := A.indicator (⇑v)
  have estimates (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in 𝓝 (0 : Chart d),
      ‖g z‖ ≤ C * ‖radius z ^ (3/2 : ℝ)‖ ∧
      ‖g z - g (flipY z)‖ ≤ ε * ‖radius z ^ (2 : ℝ)‖ := by
    filter_upwards [cap ε hε] with z hz
    unfold g
    by_cases ha : z ∈ A
    · rw [indicator_of_mem ha, indicator_of_mem ((symm z).mpr ha)]
      obtain ⟨ho,hu⟩ := okN ha.1
      have hr := (okN ha.2).2
      constructor
      · refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto hu.norm ?_
        obtain ⟨k,hk⟩ := eventually_atTop.mp (hz ho δ hδ)
        filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with i hi
        exact hull_point_bound (z := z) (hw (φ i)) fun j hj => (hk j (hi.trans hj)).1
      · refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto (hu.sub hr).norm ?_
        obtain ⟨k,hk⟩ := eventually_atTop.mp (hz ho δ hδ)
        filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with i hi
        exact hull_diff_bound (z := z) (z' := flipY z) (hw (φ i))
          fun j hj => (hk j (hi.trans hj)).2
    · rw [indicator_of_notMem ha,indicator_of_notMem (mt (symm z).mp ha),sub_zero,norm_zero]
      exact ⟨mul_nonneg hC (norm_nonneg _),mul_nonneg hε.le (norm_nonneg _)⟩
  exact ⟨g,(Lp.stronglyMeasurable v).measurable.indicator mA,
    allA.mono fun _ hz => indicator_of_mem hz _,
    Asymptotics.IsBigO.of_bound C ((estimates 1 one_pos).mono fun _ h => h.1),
    Asymptotics.IsLittleO.of_bound fun ε hε => (estimates ε hε).mono fun _ h => h.2⟩

private theorem aux_slice {g : Chart d → ℂ} {p : ℝ} (m : Measurable g)
    (b : g =O[𝓝 0] fun z => radius z ^ p) :
    ∀ᶠ z in 𝓝 (0 : Chart d),
      Integrable (fun ω : sphere (0 : Phys) 1 => g (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure := by
  obtain ⟨C,hC⟩ := b.bound
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hC
  filter_upwards [ball_mem_nhds (0 : Chart d) hr] with z hz
  have c : Continuous (fun ω : sphere (0 : Phys) 1 => (z.1, ‖z.2‖ • (ω : Phys))) := by fun_prop
  have i : Integrable (fun _ : sphere (0 : Phys) 1 => ((C * ‖radius z ^ p‖ : ℝ) : ℂ))
      sphMeasure := theoremJ_sphere_continuous_integrable continuous_const
  refine i.norm.mono' (m.comp c.measurable).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have hw : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ ball 0 r := by
    rwa [mem_ball_zero_iff, chart_norm_sphere_point, ← mem_ball_zero_iff]
  have h : ‖g (z.1, ‖z.2‖ • (ω : Phys))‖ ≤
      C * ‖radius ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ^ p‖ := hb hw
  rw [ySpherical_sphere_point (ySpherical_radius_rpow p) z ω] at h
  rw [Complex.norm_real]
  exact h.trans (Real.le_norm_self _)

private theorem aux_dipole {g : Chart d → ℂ} (m : Measurable g)
    (b : g =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ))
    (odd : (fun z => g z - g (flipY z)) =o[𝓝 0] fun z => radius z ^ (2 : ℝ)) :
    chartPi1 g =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  let u := fun z => (1/2 : ℂ) * (g z - g (flipY z))
  have mu : Measurable u :=
    measurable_const.mul (m.sub (m.comp (flipY_preserves (d := d)).measurable))
  have hu : u =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := odd.const_mul_left _
  have even (X : Dim (2*d+1)) (y : Phys) : (g - u) (X,-y) = (g - u) (X,y) := by
    simp only [Pi.sub_apply, u, flipY, neg_neg]
    ring
  refine (chartPi1_isLittleO (ySpherical_radius_rpow 2) hu).congr' ?_ EventuallyEq.rfl
  filter_upwards [aux_slice m b, aux_slice mu hu.isBigO] with z hg hi
  have e := chartPi1_eq_of_even_part (F := g) (Fe := g - u) (z := z)
    (by rw [sub_sub_cancel]; exact hi) (hg.sub hi) (even z.1)
  rw [sub_sub_cancel] at e
  exact e.symm

/-- A single weak limit for each auxiliary forcing supplies the input of
Lemma A, with no extraction of individual source components. -/
theorem aux_input {r : Row d L} {θ : ℕ → ℕ} {a : Chart d → ℂ} {f : ℕ → Chart d → ℂ}
    (hL : 0 < L) (mono : StrictMono θ) (main : r.Limit θ a)
    (eq : ∀ n, WeakPoissonOn (ball 0 L) (r.u (θ n)) (physicalSource Z ζ (r.u (θ n)) (f n) 0))
    (size : ∃ hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)),
      ∃ K : ℝ, ∀ n, ‖(hf n).toLp (f n)‖ ≤ K)
    (cap : AuxGain L f) : ∃ g, TheoremJLemmaAInput d Z ζ L a g := by
  obtain ⟨hf,K,hK⟩ := size
  obtain ⟨v,y,lim,tail⟩ := tail_means (fun n => (hf n).toLp (f n)) K hK
  have eqn := defect_weak main eq hf tail lim
  obtain ⟨g,mg,agree,b,odd⟩ := aux_cap f hf tail lim cap
  have ig : LocallyIntegrableOn g (ball 0 L) := by
    let : IsFiniteMeasure (volume.restrict (ball (0 : Chart d) L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact IntegrableOn.locallyIntegrableOn (((Lp.memLp v).integrable (by norm_num)).congr agree.symm)
  have s := main.scalar hL mono
  refine ⟨g,hL,?_,main.cont.mono ball_subset_closedBall,s.radial,s.axis,ig,
    s.gain.small.isBigO.trans (theoremJ_fst_rpow_isBigO_radius (by norm_num)),
    b,aux_dipole mg b odd⟩
  intro φ hφ hc hs
  rw [eqn φ hφ hc hs]
  apply congrArg (fun w : ℂ => (-2 : ℝ) • w)
  apply integral_congr_ae
  filter_upwards [agree] with z hz
  simp only [physicalSource, hz]


/-- Both bounds concern only the actual finite regular forcing. Changing
any fixed finite prefix does not affect either estimate. -/
def RawBounds (L : ℝ) (f : ℕ → Chart d → ℂ) : Prop :=
  (∃ K : ℝ, ∀ᶠ n in atTop, ∃ h : MemLp (f n) 2 (volume.restrict (ball 0 L)),
    ‖h.toLp (f n)‖ ≤ K) ∧ AuxGain L f

theorem RawBounds.input {r : Row d L} {θ : ℕ → ℕ} {a : Chart d → ℂ}
    {f : ℕ → Chart d → ℂ} (bounds : RawBounds L f)
    (hL : 0 < L) (mono : StrictMono θ) (main : r.Limit θ a)
    (eq : ∀ᶠ n in atTop, WeakPoissonOn (ball 0 L) (r.u (θ n))
      (physicalSource Z ζ (r.u (θ n)) (f n) 0)) :
    ∃ g, TheoremJLemmaAInput d Z ζ L a g := by
  obtain ⟨⟨K,hK⟩,C,hC,ok,full,cap⟩ := bounds
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eq.and hK)
  let shift := fun n : ℕ => n + N
  have hm : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  have tail := fun n => hN (shift n) (Nat.le_add_left _ _)
  have along : r.Limit (θ ∘ shift) a :=
    ⟨fun z hz => (main.point z hz).comp hm.tendsto_atTop,main.cont⟩
  refine aux_input (f := f ∘ shift) hL (mono.comp hm) along (fun n => (tail n).1)
    ?_ ⟨C,hC,ok,full,?_⟩
  · choose hf bound using fun n => (tail n).2
    exact ⟨hf,K,bound⟩
  · intro ε hε
    filter_upwards [cap ε hε] with z hz
    exact fun ho δ hd => hm.tendsto_atTop.eventually (hz ho δ hd)

end ThermalCrystals.Ground.JOrigin
