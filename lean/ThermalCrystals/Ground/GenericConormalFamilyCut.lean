import ThermalCrystals.Ground.GenericConormalGraphFamily

/-! # The full conormal product rule for changing physical cutoffs between orders -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGraphFamily
open TransverseDomain
open private tail restrict add glueLevel glue_nil glue_append glue from ThermalCrystals.Ground.GenericConormalGraphFamily
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)

private theorem cut (E : F →L[ℂ] H) (J : F →L[ℂ] F) (K : H →L[ℂ] H)
    (same : ∀ f, E (J f)=K (E f)) (χ : Phys → ℝ) (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ) (u : X(E)) :
    ∃ z : X(E), (observed E z =ᵐ[μ] fun x => χ x • K (observed E u x)) ∧
      ∀ V : ConormalGenerator, gen E V z =ᵐ[μ] fun x =>
        V.testDerivative χ x • K (observed E u x)+χ x • K (gen E V u x) := by
  obtain ⟨z,val,grad⟩ := exists_conormal_cut E J K same χ sm cp u
  refine ⟨z,?_,fun V => ?_⟩
  · filter_upwards [E.coeFn_compLp z.val.fst,E.coeFn_compLp u.val.fst,val] with x he hu hz
    change E.compLp z.val.fst x=χ x • K (E.compLp u.val.fst x)
    rw [he,hu,hz,E.map_smul_of_tower,same]
  · filter_upwards [grad V,E.coeFn_compLp u.val.fst] with x hg hu
    exact hg.trans (by change _=V.testDerivative χ x • K (E.compLp u.val.fst x)+_;rw [hu];rfl)

/-- Relocalize the whole existing conormal family at the new scalar and spectator
cutoffs and increase its order by one. Only the genuinely new highest derivatives
need a graph witness. Every derivative falling on a cutoff is constructed here. -/
theorem relocalize (E : F →L[ℂ] H) (J : F →L[ℂ] F) (K : H →L[ℂ] H)
    (same : ∀ f, E (J f)=K (E f)) {N : ℕ} (C : ConormalGraphFamily E N)
    (χ : Phys → ℝ) (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (gain : ∀ (V : ConormalGenerator) (w : List ConormalGenerator), w.length=N →
      ∃ z : X(E), observed E z =ᵐ[μ] fun x => χ x • K (gen E V (C.level w) x)) :
    ∃ C' : ConormalGraphFamily E (N+1), observed E (C'.level []) =ᵐ[μ] fun x => χ x • K (observed E (C.level []) x) := by
  induction N generalizing χ with
  | zero =>
    obtain ⟨u,hu,du⟩ := cut E J K same χ sm cp (C.level [])
    have branch (V : ConormalGenerator) : ∃ q : ConormalGraphFamily E 0, observed E (q.level []) =ᵐ[μ] gen E V u := by
      obtain ⟨top,ht⟩ := gain V [] rfl
      obtain ⟨lower,hl,_⟩ := cut E J K same (V.testDerivative χ) (V.testDerivative_smooth sm)
        (cp.of_isClosed_subset (isClosed_tsupport _) (V.testDerivative_support χ)) (C.level [])
      refine ⟨single E (lower+top),?_⟩
      filter_upwards [observed_add E lower top,ht,hl,du V] with x ha h₁ h₂ hd
      exact ha.trans ((congrArg₂ (·+·) h₂ h₁).trans hd.symm)
    choose parts ready using branch
    exact ⟨glue u parts ready,by simpa only [glue,glue_nil] using hu⟩
  | succ n ih =>
    obtain ⟨u,hu,du⟩ := cut E J K same χ sm cp (C.level [])
    have branch (V : ConormalGenerator) : ∃ q : ConormalGraphFamily E (n+1), observed E (q.level []) =ᵐ[μ] gen E V u := by
      let η := V.testDerivative χ
      have se := V.testDerivative_smooth sm
      have ce := cp.of_isClosed_subset (isClosed_tsupport _) (V.testDerivative_support χ)
      have lower (W : ConormalGenerator) (w : List ConormalGenerator) (legal : w.length=n) :
          ∃ z : X(E), observed E z =ᵐ[μ] fun x => η x • K (gen E W ((restrict C).level w) x) := by
        obtain ⟨z,hz,_⟩ := cut E J K same η se ce (C.level (W::w))
        refine ⟨z,?_⟩
        filter_upwards [hz,C.next W w (by omega)] with x hv hx
        exact hv.trans (congrArg (fun a => η x • K a) hx)
      obtain ⟨L,hl⟩ := ih (restrict C) η se ce lower
      obtain ⟨T,ht⟩ := ih (tail C V) χ sm cp (fun W w hw => gain W (w++[V]) (by simpa using hw))
      refine ⟨add L T,?_⟩
      filter_upwards [observed_add E (L.level []) (T.level []),hl,ht,C.next V [] (by simp),du V] with x ha h₁ h₂ hs hd
      change observed E (L.level []+T.level []) x=_
      change observed E (T.level []) x=χ x • K (observed E (C.level [V]) x) at h₂
      rw [hs] at h₂
      exact ha.trans ((congrArg₂ (·+·) h₁ h₂).trans hd.symm)
    choose parts ready using branch
    exact ⟨glue u parts ready,by simpa only [glue,glue_nil] using hu⟩

end ThermalCrystals.Ground.ColumnEngine.ConormalGraphFamily
