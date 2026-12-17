import ThermalCrystals.Ground.TheoremJTestedEqLift
import ThermalCrystals.Ground.DefectGain
import ThermalCrystals.Ground.DefectBound
import ThermalCrystals.Ground.DefectWeak
import ThermalCrystals.Ground.DefectCap
import ThermalCrystals.Ground.ShortConvex
import ThermalCrystals.Ground.OriginDataLocal
import ThermalCrystals.Ground.DirectLimit

/-! The image enters the six-row argument only through its dipole.
Use the limit equations and source classes for the remaining transfers. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {n₀ n₁ k : ℕ} {e₀ : Fin n₀ → ℕ} {e₁ : Fin n₁ → ℕ} {Z ζ L : ℝ}

/-- The Taylor error need not converge pointwise. Pass the whole physical
forcing to a weak limit. The common ninth-order cap survives convex means
and supplies the two projected little-o estimates on the same representative. -/
theorem force_error {r : Row k L} {θ : ℕ → ℕ} {a g : Chart k → ℂ}
    {f : ℕ → Chart k → ℂ} {B : ℝ} (hL : 0 < L) (mono : StrictMono θ)
    (main : r.Limit θ a) (classes : TheoremJSourceClasses k L g)
    (eq : ∀ n, WeakPoissonOn (ball 0 L) (r.u (θ n)) (physicalSource Z ζ (r.u (θ n)) (f n) 0))
    (size : ∃ hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)),
      ∃ K : ℝ, ∀ n, ‖(hf n).toLp (f n)‖ ≤ K)
    (hB : 0 ≤ B)
    (cap : ∀ᵐ z ∂volume.restrict (ball (0 : Chart k) L),
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ‖f n z - g z‖ ≤ B * ‖z.1‖^9 + δ)
    (cg : ContinuousOn g (ball 0 L)) :
    ∃ e : Chart k → ℂ, TheoremJLemmaAInput k Z ζ L a (fun z => g z + e z) ∧
      SphereSliceIntegrable e L ∧ (chartPi1 e =o[𝓝 0] fun z => radius z ^ (4:ℝ)) := by
  obtain ⟨hf,K,hK⟩ := size
  obtain ⟨v,y,lim,tail⟩ := tail_means (fun n => (hf n).toLp (f n)) K hK
  have eqn := defect_weak main eq hf tail lim
  obtain ⟨e,me,bnd,ev⟩ := defect_cap hB f hf tail lim g cg cap
  obtain ⟨ei,es,eb,eg,eg4⟩ := defect_gain hL e me hB bnd
  obtain ⟨gi,gb,gg⟩ := theoremJ_sourceClasses k L g hL classes
  have s := main.scalar hL mono
  refine ⟨e,⟨hL,?_,main.cont.mono ball_subset_closedBall,s.radial,s.axis,gi.add ei,
    s.gain.small.isBigO.trans (theoremJ_fst_rpow_isBigO_radius (by norm_num)),
    gb.add eb,?_⟩,es,eg4⟩
  · refine (WeakPoissonOn.congr_ae (EventuallyEq.refl _ _) ?_).mp eqn
    filter_upwards [ev] with z hz
    change g z + e z = v z at hz
    simp only [physicalSource,hz]
  · refine theoremJ_isLittleO_congr_ball hL ?_ (gg.add eg)
    intro z hz
    exact chartPi1_add_at
      (theoremJ_slice_integrable_of_sphereSlice (theoremJ_sphereSlice_of_continuousOn cg) hz)
      (theoremJ_slice_integrable_of_sphereSlice es hz)

theorem Pieces.obstruction (P : Pieces k e₀ e₁ ζ L)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (hZ : 0 ≤ Z) (hζ : 0 < ζ) {i : Fin 3} {δ : ℝ} (hδ : 0 < δ)
    (hu : δ ^ 2 / 8 ≤ (theoremJ_u P.H P.ψ i).re)
    (hL : 0 < L) {aΞ : Chart k → ℂ} {a : Limits k e₀ e₁}
    (ca : ContinuousOn aΞ (ball 0 L)) (ci : ContinuousOn (a (.inl ())) (ball 0 L))
    (zero : P.f₅ = 0)
    (principal : ContinuousOn (P.source Z aΞ a) (ball 0 L) →
      ∃ e : Chart k → ℂ, TheoremJLemmaAInput k Z ζ L aΞ (fun z => P.source Z aΞ a z + e z) ∧
        SphereSliceIntegrable e L ∧ (chartPi1 e =o[𝓝 0] fun z => radius z ^ (4:ℝ)))
    (image : chartPi1 (a (.inl ())) =o[𝓝 0] fun z => radius z ^ (4:ℝ))
    (aux : ∀ t, ∃ g, TheoremJLemmaAInput (degree k e₀ e₁ (.inr t)) Z ζ L
      (a (.inr t)) g) : False := by
  choose g hg using aux
  let aA := a (.inl ())
  let aE := fun j => a (.inr (.inl j))
  let a₀ := fun j => a (.inr (.inr (.inl j)))
  let a₁ := fun j => a (.inr (.inr (.inr j)))
  let gE := fun j => g (.inl j)
  let g₀ := fun j => g (.inr (.inl j))
  let g₁ := fun j => g (.inr (.inr j))
  have instE (j) : TheoremJLemmaAInput k Z ζ L (aE j) (gE j) := hg (.inl j)
  have inst₀ (j) : TheoremJLemmaAInput (e₀ j) Z ζ L (a₀ j) (g₀ j) := hg (.inr (.inl j))
  have inst₁ (j) : TheoremJLemmaAInput (e₁ j) Z ζ L (a₁ j) (g₁ j) := hg (.inr (.inr j))
  have hC := theoremJ_pi1_continuousOn
  have out : ∀ {e : ℕ} {a g : Chart e → ℂ}, TheoremJLemmaAInput e Z ζ L a g →
      TheoremJLemmaAOutput e Z ζ L a g :=
    fun h => theoremJ_lemmaA hW hC hI _ Z ζ L _ _ h
  have hsnd : ∀ b : Fin 3, Continuous fun z : Chart k => ((z.2 b : ℝ) : ℂ) := fun b => by
    fun_prop
  -- the six rows
  let f₁ : Chart k → ℂ := fun z => P.C * aΞ z
  let f₂ : Chart k → ℂ := fun z => -aA z
  let f₃ : Chart k → ℂ := fun z => -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
      (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * P.σ b c z) +
      P.w z.2 * aΞ z + P.r₃ z)
  let f₄ : Chart k → ℂ := fun z =>
      (∑ i : Fin n₀, P.c₀ i * radialTransfer (e₀ i) k (a₀ i) z) +
      (∑ i : Fin n₁, P.p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z) +
      (∑ i : Fin P.n₂, (‖z.1‖ ^ P.q₂ i : ℝ) * P.h₂ i z)
  let f₆ : Chart k → ℂ := fun z =>
      ((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ) *
        ((∑ i : Fin 3, (P.E i z.2 : ℂ) * (P.ψ i z.2 + P.ρψ i z)) +
          ∑ a : Fin 3, (P.φ a z.2 + P.ρφ a z))
  have c₁ : ContinuousOn f₁ (ball 0 L) := continuousOn_const.mul ca
  have c₂ : ContinuousOn f₂ (ball 0 L) := ci.neg
  have c₃ : ContinuousOn f₃ (ball 0 L) := by
    have hw : Continuous fun z : Chart k => P.w z.2 := P.w_cont.comp continuous_snd
    refine ((((continuousOn_finsetSum _ fun b _ =>
      (hsnd b).continuousOn.mul (instE b).cont).add
      (continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
        ((hsnd b).continuousOn.mul (hsnd c).continuousOn).mul (P.σ_cont b c))).add
      (hw.continuousOn.mul ca)).add P.r₃_cont).neg
  have c₄ : ContinuousOn f₄ (ball 0 L) := by
    refine ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (theoremJ_radialTransfer_continuousOn (inst₀ i).cont)).add
      (continuousOn_finsetSum _ fun i _ => ((P.p₁_cont i).comp continuous_snd).continuousOn.mul
        (theoremJ_radialTransfer_continuousOn (inst₁ i).cont))).add
      (continuousOn_finsetSum _ fun i _ => ?_)
    have hr := theoremJ_fst_rpow_continuous (d := k) (show 0 ≤ P.q₂ i by linarith [P.q₂_ge i])
    exact (Complex.continuous_ofReal.comp hr).continuousOn.mul (P.h₂_cont i)
  have c₆ : ContinuousOn f₆ (ball 0 L) := by
    have hE : ∀ i, Continuous fun z : Chart k => (P.E i z.2 : ℂ) := fun i => by
      have := P.pair.cont i; fun_prop
    have hψ : ∀ i, Continuous fun z : Chart k => P.ψ i z.2 := fun i =>
      (P.cuspψ i).cont.comp continuous_snd
    have hφ : ∀ a, Continuous fun z : Chart k => P.φ a z.2 := fun a =>
      (P.cuspφ a).cont.comp continuous_snd
    have hpre : Continuous fun z : Chart k =>
        (((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ)) := by
      fun_prop
    exact hpre.continuousOn.mul ((continuousOn_finsetSum _ fun i _ =>
      (hE i).continuousOn.mul ((hψ i).continuousOn.add (P.ρψ_cont i))).add
      (continuousOn_finsetSum _ fun a _ => (hφ a).continuousOn.add (P.ρφ_cont a)))
  have base : ContinuousOn (P.source Z aΞ a) (ball 0 L) :=
    ((((c₁.add c₂).add c₃).add c₄).add P.f₅_cont).add c₆
  obtain ⟨e,instΞ,slices,e4⟩ := principal base
  let actual := fun z => P.source Z aΞ a z + e z
  have mainOut := out instΞ
  have hR : TheoremJRows k Z ζ L actual (theoremJ_alpha P.E₀ P.βψ P.βφ) (theoremJ_u P.H P.ψ) := by
    refine ⟨⟨f₁, f₂, f₃, f₄, e, f₆, ?_, ?_, slices,
      theoremJ_row1 k Z ζ L P.C aΞ actual mainOut,
      by change chartPi1 (fun z => -aA z) =o[𝓝 0] _; rw [chartPi1_neg]; exact image.neg_left,
      theoremJ_row3 k Z ζ L aE gE P.σ P.w aΞ actual P.r₃ P.Cw P.C₃ hL
        (fun b => out (instE b)) (fun b => (instE b).cont) P.σ_cont P.σ_gain
        mainOut instΞ.cont P.w_cont P.w_bound P.r₃_cont P.r₃_bound,
      theoremJ_row4 k Z ζ L n₀ n₁ P.n₂ e₀ P.c₀ a₀ g₀ e₁ P.p₁ a₁ g₁ P.Cp P.q₂
        P.h₂ hL P.e₀_le (fun i => out (inst₀ i)) (fun i => (inst₀ i).cont) P.e₁_le
        (fun i => out (inst₁ i)) (fun i => (inst₁ i).cont) P.p₁_cont P.p₁_lip P.q₂_ge
        P.h₂_cont (fun i => theoremJ_dipoleGain_of_centred hL (P.h₂_cont i) (P.h₂_gain i)),
      e4,
      theoremJ_row6 k Z ζ L P.E P.E₀ P.H P.Q P.ψ P.φ P.βψ P.βφ P.ρψ P.ρφ hL P.pair P.cuspψ
        P.cuspφ P.ρψ_cont P.ρψ_gain P.ρφ_cont P.ρφ_gain⟩⟩
    · intro z _
      change f₁ z + f₂ z + f₃ z + f₄ z + P.f₅ z + f₆ z + e z =
        f₁ z + f₂ z + f₃ z + f₄ z + e z + f₆ z
      rw [zero,Pi.zero_apply,add_zero,add_right_comm]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [c₁, c₂, c₃, c₄, c₆]
  have corner := theoremJ_assembly hW hC hI k Z ζ L aΞ actual
    (theoremJ_alpha P.E₀ P.βψ P.βφ) (theoremJ_u P.H P.ψ) i δ hZ hζ
    instΞ hR hu
  exact hδ.ne' (cornerParent_dipole_eq_zero corner).2

end ThermalCrystals.Ground.JOrigin
