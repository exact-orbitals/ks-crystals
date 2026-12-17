import ThermalCrystals.Ground.GroundTaggedHessian
import ThermalCrystals.SharedCountReplacement
import ThermalCrystals.SharedCountRestrictedTransfer

/-!
# Local count moments of a ground ensemble

Entropy-free transfer on the physical configuration law gives a capped-event
estimate in every sufficiently large cell. The particle cap controls the
remaining cells. A finite translated ball cover then yields both the
superlinear count tail and its integrated exponential moment.
-/

noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped Classical ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- Extend the large-cell capped-event estimate to every ground cell and every threshold at least four. -/
theorem ground_capped_of_large {W A r Cu Bu cu K₁ : ℝ} {L₀ : ℕ} (_hr : 0 < r) (hCu : 0 ≤ Cu)
    (hBu : 0 ≤ Bu) (hcu : 0 < cu)
    (main : ∀ {l : ℕ} {hl : 1 ≤ l} (state : GroundCell M l hl) (z : Phys) (K : ℝ), L₀ ≤ l → K₁ ≤ K →
      4 ≤ K → 2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl) →
      state.configurationLaw.real {x | K ≤ taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r) x ∧
          taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z (2*((2*W+2)*r+3*r))) x ≤ A*K} ≤
        Cu / K^(3:ℕ) * state.configurationLaw.real
          {x | A*K ≤ taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z (2*((2*W+2)*r+3*r))) x} +
        Bu * Real.exp (-cu * K^(5/4:ℝ))) :
    ∃ Bc ≥ (0:ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (state : GroundCell M l hl) (z : Phys) (K : ℝ), 4 ≤ K →
        let S := Λ.supercell l hl
        let small := taggedCount (N := M.q*l^3) (radialCoreBall S z r)
        let large := taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
        state.configurationLaw.real {x | K ≤ small x ∧ large x ≤ A*K} ≤
          Cu / K^(3:ℕ) * state.configurationLaw.real {x | A*K ≤ large x} +
            Bc * Real.exp (-cu * K^(5/4:ℝ)) := by
  let a2 := 2*((2*W+2)*r+3*r)
  let inj := greenInjectivityRadius Λ
  have injPos : 0 < inj := (greenInjectivityRadius_spec Λ).1
  let N₀ := (M.q:ℝ) * (max (a2/inj) L₀)^3
  let K₂ := max K₁ N₀
  refine ⟨max Bu (Real.exp (cu*K₂^(5/4:ℝ))), le_max_of_le_left hBu, ?_⟩
  intro l hl state z K hK S small large
  let ν := state.configurationLaw
  have K0 : 0 ≤ K := by linarith
  have rest : 0 ≤ Cu / K^(3:ℕ) * ν.real {x | A*K ≤ large x} := by positivity
  have weak : Bu * Real.exp (-cu * K^(5/4:ℝ)) ≤
      max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have triv (hKK : K ≤ K₂) (E : Set (SectorConfig (M.q*l^3))) : ν.real E ≤
      Cu / K^(3:ℕ) * ν.real {x | A*K ≤ large x} +
        max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) := by
    have h := PhysicalBoundary.small_threshold_bound ν E K0 hKK hcu.le (by norm_num : (0:ℝ) ≤ 5/4)
    have h2 : Real.exp (cu*K₂^(5/4:ℝ)) * Real.exp (-cu * K^(5/4:ℝ)) ≤
        max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    linarith
  by_cases fitL : a2 < greenInjectivityRadius S ∧ L₀ ≤ l
  · obtain ⟨fit, lbig⟩ := fitL
    by_cases big : K₁ ≤ K
    · have h := main state z K lbig big hK fit
      exact h.trans (by linarith)
    · exact triv ((le_of_not_ge big).trans (le_max_left _ _)) _
  · have scale := BlobBudget.window_supercell_injectivity Λ l hl
    have lsmall : (l:ℝ) ≤ max (a2/inj) L₀ := by
      by_cases fit : a2 < greenInjectivityRadius S
      · have : l < L₀ := lt_of_not_ge (fun h => fitL ⟨fit, h⟩)
        exact le_max_of_le_right (by exact_mod_cast this.le)
      · apply le_max_of_le_left
        rw [le_div_iff₀ injPos]
        have : ¬ a2 < (l:ℝ)*inj := by rw [← scale]; exact fit
        linarith
    have count (x : SectorConfig (M.q*l^3)) : small x ≤ N₀ := by
      have h1 : small x ≤ ((M.q*l^3 : ℕ) : ℝ) := by
        change (((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card : ℕ) : ℝ) ≤ _
        exact_mod_cast (show (Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card ≤ M.q*l^3 by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (M.q*l^3))) (fun i => (x i).1 ∈ radialCoreBall S z r))
      have h2 : ((M.q*l^3 : ℕ) : ℝ) ≤ N₀ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) lsmall 3) (Nat.cast_nonneg _)
      exact h1.trans h2
    by_cases low : K ≤ N₀
    · exact triv (low.trans (le_max_right _ _)) _
    · have empty : {x | K ≤ small x ∧ large x ≤ A*K} = (∅ : Set (SectorConfig (M.q*l^3))) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact low (hx.1.trans (count x))
      rw [empty, measureReal_empty]
      positivity

/-- The capped-event estimate for physical ground ensembles. -/
def GroundUpperTransition (M : NeutralMotif Λ) (W : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r ≥ r₀, ∃ C ≥ (0:ℝ), ∃ Bc ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ {l : ℕ} {hl : 1 ≤ l} (state : GroundCell M l hl) (z : Phys) (K : ℝ), 4 ≤ K →
      let S := Λ.supercell l hl
      let small := taggedCount (N := M.q*l^3) (radialCoreBall S z r)
      let large := taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
      state.configurationLaw.real {x | K ≤ small x ∧ large x ≤ A*K} ≤
        C / K^(3:ℕ) * state.configurationLaw.real {x | A*K ≤ large x} +
          Bc * Real.exp (-c * K^(5/4:ℝ))

/-- Iterate the capped-event estimate at translated ball centres. -/
theorem groundCountExpMoment_of_upper {W : ℝ} (hW : 0 < W) (upper : GroundUpperTransition M W) :
    GroundCountExpMoment M := by
  let κ := 2*((2*W+2)+3)
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨m, hm, cover⟩ := projected_ball_tag_cover_scaled (E := Phys) hκ
  have hA : (0:ℝ) < (m:ℝ)*2 := by positivity
  obtain ⟨r, hr, trans⟩ := upper _ hA
  have rpos := hr
  obtain ⟨C, hC, Bc, hBc, c, hc, gate⟩ := trans r le_rfl
  obtain ⟨D, hD, estimate⟩ := local_count_exp_moment_of_upper_transition hm
    (s := 5/4) (by norm_num) (scale := 2) (by norm_num) hC hBc hc (K₀ := 4) (by norm_num)
  refine ⟨r, rpos, c, hc, D, hD, ?_⟩
  intro l hl state z small
  let S := Λ.supercell l hl
  let large := fun z => taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
  let X (z : Phys) (x : Fin (M.q*l^3) → Cell × Fin 2) :=
    (Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card
  have meas (z : Phys) : Measurable (X z) := by
    have h := (measurable_taggedCount (N := M.q*l^3) (measurableSet_radialCoreBall S z r)).nat_floor
    change Measurable (fun x => ⌊((X z x : ℕ) : ℝ)⌋₊) at h
    simpa using h
  apply estimate state.configurationLaw X large (M.q*l^3) meas
  · intro z x
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin (M.q*l^3))) (fun i => (x i).1 ∈ radialCoreBall S z r)
  · intro z
    obtain ⟨offset, hoff⟩ := cover r rpos
    refine ⟨fun j => z + offset j, ?_⟩
    intro x
    have h := hoff (fun v => toCell (toCoord S v)) z (fun i => (x i).1)
    have e : 2*((2*W+2)*r+3*r) = κ*r := by ring
    change ((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z (2*((2*W+2)*r+3*r)))).card : ℝ) ≤
      ∑ j, ((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S (z + offset j) r)).card : ℝ)
    rw [e]
    exact_mod_cast h
  · intro z K hK
    have h := gate state z K hK
    have e : (m:ℝ)*2*K = (m:ℝ)*(2*K) := by ring
    simp only [e] at h
    exact h

/-- The calibrated construction selects a restricted gate with its retained mass,
kinetic budget and entropy-free gain on the ground configuration law. -/
def GroundRestrictedCountTransfer (M : NeutralMotif Λ) (W c₂ Ak Dk : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ r > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ L₀ : ℕ,
      ∀ {l : ℕ} {hl : 1 ≤ l}, L₀ ≤ l → ∀ (B : GroundCell M l hl) (z : Phys) (K : ℝ), 4 ≤ K →
        2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl) →
        RestrictedTransfer (Λ.supercell l hl) B.configurationLaw z W r K (A*K) 0 c₂ C₁ C₂ Ak Dk

/-- A restricted gate can be normalized when its accepted mass exceeds one.
This gives the auxiliary entropy inequality used by the existing scalar
absorption theorem even for abstract restricted data without a pointwise gate bound. -/
private theorem restricted_of_zero {S : Lattice} {N : ℕ} {ν : Measure (SectorConfig N)}
    [IsProbabilityMeasure ν] {z : Phys} {W r K b c₂ C₁ C₂ Ak Dk : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hc₂ : 0 ≤ c₂) (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk)
    (raw : RestrictedTransfer S ν z W r K b 0 c₂ C₁ C₂ Ak Dk) :
    RestrictedTransfer S ν z W r K b 1 c₂ C₁ C₂ Ak Dk := by
  obtain ⟨f, J, retain, kin, tr⟩ := raw
  let p := ∫ x, (f x)^2 ∂ν
  let T := ∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  let a := (2*W+2)*r+3*r
  let H := {x : SectorConfig N | K ≤ taggedCount (radialCoreBall S z r) x ∧
    taggedCount (radialCoreBall S z (2*a)) x ≤ b}
  let tail := {x : SectorConfig N | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let d := (K^(1/4:ℝ))^2*(Dk/r^2)*(2*b)+4*Ak*(Dk/ℓ^2)
  let q := 3*(Ak*(Dk/r^2)/b)*ν.real tail
  let loss := C₁*K^2/r^2 + C₂*K^(3/2:ℝ)
  let g := c₂*K^2/r
  have p0 : 0 ≤ p := integral_nonneg fun _ => sq_nonneg _
  have lk0 : 0 ≤ leak := (Real.exp_pos _).le
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  change T ≤ 4*(d*(p+leak)) + q at kin
  change c₂*K^2*(p-leak)/r - p*loss ≤ 0*Real.negMulLog p + T/2 at tr
  have gain : g*(p-leak) - p*loss ≤ T/2 := by
    calc _ = c₂*K^2*(p-leak)/r - p*loss := by dsimp only [g]; ring
         _ ≤ T/2 := by simpa only [zero_mul, zero_add] using tr
  by_cases hp : p ≤ 1
  · refine ⟨f, J, retain, kin, ?_⟩
    change c₂*K^2*(p-leak)/r - p*loss ≤ 1*Real.negMulLog p + T/2
    linarith only [tr, Real.negMulLog_nonneg p0 hp]
  have hp1 : 1 < p := lt_of_not_ge hp
  let u := (Real.sqrt p)⁻¹
  have u2p : u^2*p = 1 := by
    dsimp only [u]
    rw [inv_pow, Real.sq_sqrt p0, inv_mul_cancel₀ (by linarith)]
  have hu2 : u^2 ≤ 1 := by nlinarith only [u2p, hp1, sq_nonneg u]
  let J' : GateKinetic.Derivatives S (u • f) :=
    { d := fun i j => u • J.d i j, dd := fun i j => u • J.dd i j
      first := fun i j x t => (J.first i j x t).const_mul u
      second := fun i j x t => (J.second i j x t).const_mul u }
  have en (v : GateKinetic.Rep N) :
      (∫ x, ((u • v) x)^2 ∂ν) = u^2*(∫ x, (v x)^2 ∂ν) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  have mass : (∫ x, ((u • f) x)^2 ∂ν) = 1 := (en f).trans u2p
  have cost : (∑ i, ∑ j, ∫ x, (J'.d i j x)^2 ∂ν) = u^2*T := by
    dsimp only [J', T]
    simp_rw [en, ← Finset.mul_sum]
  refine ⟨u • f, J', ?_, ?_, ?_⟩
  · change (3/4)*ν.real H ≤ (∫ x, ((u • f) x)^2 ∂ν) + leak
    rw [mass]
    linarith only [measureReal_le_one (μ := ν) (s := H), lk0]
  · change _ ≤ 4*(d*((∫ x, ((u • f) x)^2 ∂ν) + leak)) + q
    rw [mass, cost]
    have h1 := mul_le_mul_of_nonneg_left kin (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hu2 (mul_nonneg hd lk0)
    have h3 := mul_le_mul_of_nonneg_right hu2 hq
    nlinarith only [h1, h2, h3, congrArg (fun v => d*v) u2p]
  · change c₂*K^2*((∫ x, ((u • f) x)^2 ∂ν)-leak)/r -
        (∫ x, ((u • f) x)^2 ∂ν)*loss ≤ 1*Real.negMulLog _ + _
    rw [mass, cost, Real.negMulLog_one]
    have h1 := mul_le_mul_of_nonneg_left gain (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hu2 (mul_nonneg hg lk0)
    have h3 := congrArg (fun v => g*v) u2p
    have h4 := congrArg (fun v => loss*v) u2p
    rw [show c₂*K^2*(1-leak)/r = g*(1-leak) by dsimp only [g]; ring]
    nlinarith only [h1, h2, h3, h4]

/-- The restricted gate of the calibrated trial gives the ground count moment. -/
theorem groundCountExpMoment_of_restricted {W c₂ Ak Dk : ℝ} (hW : 0 < W) (hc₂ : 0 < c₂)
    (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk) (law : GroundRestrictedCountTransfer M W c₂ Ak Dk) :
    GroundCountExpMoment M := by
  apply groundCountExpMoment_of_upper hW
  intro A hA
  obtain ⟨C₁, hC₁, trans⟩ := law A hA
  obtain ⟨r₀, hr₀, absorb⟩ := upper_transition_of_restricted hW hc₂ hA hC₁ (τ := 1) one_pos hAk hDk
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  have rpos := hr₀.trans_le hr
  obtain ⟨C₂, hC₂, L₀, trR⟩ := trans r rpos
  obtain ⟨Cu, hCu, Bu, hBu, cu, hcu, K₁, _, main⟩ := absorb r hr C₂ hC₂
  obtain ⟨Bc, hBc, all⟩ := ground_capped_of_large (M := M) (W := W) (A := A) (L₀ := L₀)
    rpos hCu hBu hcu (by
      intro l hl Γ z K big hKK hK fit
      exact main _ Γ.configurationLaw z K hKK (restricted_of_zero rpos (by positivity) hc₂.le hAk hDk
        (trR big Γ z K hK fit)))
  exact ⟨Cu, hCu, Bc, hBc, cu, hcu, all⟩

end ThermalCrystals.Ground
