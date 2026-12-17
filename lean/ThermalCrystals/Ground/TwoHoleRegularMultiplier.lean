import ThermalCrystals.Ground.TwoHoleExteriorMultiplier

/-! # The regularized physical increment as a smooth compact-exterior multiplier -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_openQuotient greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private moving_green from ThermalCrystals.Ground.TwoHoleExteriorMultiplier

private theorem lifted_green {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (θ : Cell)
    {f : D → Phys} (hf : ContDiff ℝ ∞ f) {U : Set D}
    (clear : ∀ z ∈ U, θ+greenProjection S (f z) ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => g.value (θ+greenProjection S (f z))) U := by
  obtain ⟨t,ht⟩ := (greenProjection_openQuotient S).surjective θ
  have eq (z : D) : S.lift g.value (t+f z) = g.value (θ+greenProjection S (f z)) := by
    change g.value (greenProjection S (t+f z)) = _
    rw [greenProjection_add,ht]
  simp_rw [← eq]
  apply g.smooth.comp (contDiff_const.add hf).contDiffOn
  intro z hz
  change greenProjection S (t+f z) ≠ 0
  rw [greenProjection_add,ht]
  exact clear z hz

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
local notation "S" => Λ.supercell l hl

private def nuclearPart {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (c : Cell) (x : Phys) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ t : M.Site, M.charge t *
    (if nucleusCell M l hl j t=c then twoHoleOwnRegular g x else g.value ((c+greenProjection S x)-nucleusCell M l hl j t))

private theorem nuclearPart_eq {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (c : Cell) (x : Phys) :
    letI := M.fintypeSite
    nuclearPart M l hl g c x =
      (∑ j : Fin 3 → Fin l, ∑ t : M.Site, M.charge t*g.value ((c+greenProjection S x)-nucleusCell M l hl j t)) -
        twoHoleSiteCharge M l hl c*twoHolePoleCorrection g x := by
  classical
  let := M.fintypeSite
  unfold nuclearPart twoHoleSiteCharge
  simp only [Finset.sum_mul, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with h
  · rw [h,add_sub_cancel_left]
    change _ = _-M.charge t*(g.value (greenProjection S x)-twoHoleOwnRegular g x)
    ring
  · simp

private theorem nuclearPart_smooth {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (c : Cell)
    {a : ℝ} (inj : a ≤ greenInjectivityRadius S)
    (clear : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ c →
      (c+greenProjection S x)-nucleusCell M l hl j t ≠ 0) :
    ContDiffOn ℝ ∞ (nuclearPart M l hl g c) (ball 0 a) := by
  let := M.fintypeSite
  unfold nuclearPart
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro t _
  apply contDiffOn_const.mul
  by_cases h : nucleusCell M l hl j t=c
  · simp only [h, ↓reduceIte]
    exact (twoHoleOwnRegular_smooth g).mono (ball_subset_ball inj)
  · simp only [h, ↓reduceIte]
    have eq (x : Phys) : (c+greenProjection S x)-nucleusCell M l hl j t = c-nucleusCell M l hl j t+greenProjection S x := by abel
    simp_rw [eq]
    exact lifted_green g _ contDiff_id (fun x hx => eq x ▸ clear x (mem_ball_zero_iff.mp hx) j t h)

private theorem oneTag_model {n : ℕ} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    (X Y c : Cell) (δ : ℝ) {a : ℝ} (ha : 0<a) (inj : a ≤ greenInjectivityRadius S)
    (clear : ∀ x : Phys, ‖x‖<a → ∀ q : twoHoleExteriorSet n X Y δ, ∀ i, TorusDistGe S a ((q.val i).1-(c+greenProjection S x)))
    (hn : ∀ x : Phys, ‖x‖<a → ∀ j t, nucleusCell M l hl j t ≠ c → (c+greenProjection S x)-nucleusCell M l hl j t ≠ 0) :
    ∃ F : Phys → C(twoHoleExteriorSet n X Y δ,ℝ), ContDiffOn ℝ ∞ F (ball 0 (a/4)) ∧
    ∀ x : Phys, ‖x‖<a/4 → ∀ q : twoHoleExteriorSet n X Y δ, F x q = twoHoleOneTagIncrement M l hl g c x q.val := by
  classical
  let := M.fintypeSite
  let K := twoHoleExteriorSet n X Y δ
  have models (i : Fin n) := moving_green l hl hG g (K := K) (fun q => (q.val i).1-c)
    ((((continuous_apply i).comp continuous_subtype_val).fst.sub continuous_const)) ha
    (fun x hx q => by simpa only [sub_add_eq_sub_sub] using clear x hx q i)
  choose f hf he using models
  let A (x : Phys) : C(K,ℝ) := (∑ i, f i x) - nuclearPart M l hl g c x • (1:C(K,ℝ))
  have sa : ContDiffOn ℝ ∞ A (ball 0 (a/4)) := (ContDiffOn.sum fun i _ => (hf i).contDiffOn).sub
    (((nuclearPart_smooth M l hl g c inj hn).mono (ball_subset_ball (by linarith))).smul contDiffOn_const)
  have ev (x : Phys) (hx : ‖x‖<a/4) (q : K) : A x q = twoHoleTaggedPotential M l hl g.value q.val (c+greenProjection S x)+
      twoHoleSiteCharge M l hl c*twoHolePoleCorrection g x := by
    change ((∑ i, f i x) q) - nuclearPart M l hl g c x*1 = _
    rw [ContinuousMap.sum_apply,nuclearPart_eq]
    simp only [he _ x hx q,mul_one,twoHoleTaggedPotential]
    have eq (i : Fin n) : (q.val i).1-c-greenProjection S x = (q.val i).1-(c+greenProjection S x) := by abel
    simp only [eq]
    ring
  refine ⟨fun x => A x-A 0,sa.sub contDiffOn_const,?_⟩
  intro x hx q
  change A x q-A 0 q=_
  rw [ev x hx,ev 0 (by simpa using (show 0<a/4 by positivity))]
  simp only [greenProjection_zero,add_zero,twoHoleOneTagIncrement]
  ring


end

open private packet_pair_clearance from ThermalCrystals.Ground.TwoHoleFormLower
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy

private theorem separated_coordinate_zero (P : (Phys × Phys) →L[ℝ] Phys) {f : Phys → ℝ}
    {a : ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 a)) {z : Phys × Phys} (hz : P z ∈ ball 0 a)
    {d : ℕ} (t : Fin d → Phys × Phys) (j : Fin d) (zero : P (t j) = 0) :
    iteratedFDeriv ℝ d (f ∘ P) z t = 0 := by
  have open' : IsOpen (P ⁻¹' ball 0 a) := isOpen_ball.preimage P.continuous
  have smooth := hf.comp_continuousLinearMap P
  have eq := P.iteratedFDerivWithin_comp_right hf isOpen_ball.uniqueDiffOn open'.uniqueDiffOn hz (i := d) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv open'.uniqueDiffOn ((smooth.contDiffAt (open'.mem_nhds hz)).of_le (by simp)) hz] at eq
  rw [eq,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ j zero

/-- On a physical patch fixed before the cell size and ensemble, the actual Coulomb increment
is smooth in the supremum norm on all remaining configurations outside the two holes. -/
theorem exists_twoHole_compact_multiplier {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ : ℝ, 0<δ₀ ∧ ∀ δ : ℝ, 0<δ → δ≤δ₀ → ∃ a : ℝ, 0<a ∧ ∃ L₀ : ℕ, ∀ l hl, L₀≤l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∃ F : Phys × Phys → C(twoHoleExteriorSet n X Y (δ/(l:ℝ)),ℝ), ContDiffOn ℝ ∞ F (ball 0 a) ∧
      (∀ z ∈ ball 0 a, ∀ q : twoHoleExteriorSet n X Y (δ/(l:ℝ)), F z q = E.twoHolePotentialIncrement hN g X Y z q.val) ∧
      ∀ z ∈ ball 0 a, ∀ q : twoHoleExteriorSet n X Y (δ/(l:ℝ)), ∀ d (t : Fin d → Phys × Phys),
        (∃ i, (t i).1=0) → (∃ j, (t j).2=0) →
        iteratedFDeriv ℝ d (fun w => E.twoHolePotentialIncrement hN g X Y w q.val) z t =
          iteratedFDeriv ℝ d (fun w : Phys × Phys => twoHoleSelectedPairIncrement g X Y w.1 w.2) z t := by
  obtain ⟨d,hd,L₁,gap⟩ := eventually_dist_twoHoleProjection_ge Λ hne
  obtain ⟨dc,hdc,sc⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨dR,hdR,sR⟩ := exists_crystalNucleus_clearance M R
  refine ⟨d/4,by positivity,?_⟩
  intro δ hδ small
  let k := ‖toCoordCLM Λ‖
  let a := min (δ/(2*(k+1))) (min (dc/4) (dR/4))
  have hk : 0 ≤ k := norm_nonneg _
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ak : a ≤ δ/(2*(k+1)) := min_le_left ..
  have ac : a ≤ dc/4 := (min_le_right ..).trans (min_le_left ..)
  have ar : a ≤ dR/4 := (min_le_right ..).trans (min_le_right ..)
  have fit : k*(a+a) < 2*δ := by
    have h := (le_div_iff₀ (show 0 < 2*(k+1) by positivity)).mp ak
    nlinarith
  obtain ⟨L₂,inj⟩ := exists_supercell_injectivity_gt Λ (2*a)
  refine ⟨a/4,by positivity,max L₁ L₂,?_⟩
  intro l hl large E n hN g S X Y
  let K := twoHoleExteriorSet n X Y (δ/(l:ℝ))
  have hi : a ≤ greenInjectivityRadius S := (show a ≤ 2*a by linarith).trans (inj l hl ((le_max_right ..).trans large)).le
  have geom (x y : Phys) (hx : ‖x‖<a) (hy : ‖y‖<a) (q : K) (i : Fin n) :
      TorusDistGe S a ((q.val i).1-(X+greenProjection S x)) ∧ TorusDistGe S a ((q.val i).1-(Y+greenProjection S y)) := by
    have ex : dist (c+x) c ≤ a := by simpa [dist_eq_norm] using hx.le
    have ey : dist (R+y) R ≤ a := by simpa [dist_eq_norm] using hy.le
    have h := twoHoleSupport_excludes_packets (p := (0,0,0,q.val)) hl ex ey fit fit q.property i
    simpa only [greenProjection_add] using And.intro
      (torusDist_of_notMem_packet (p := q.val i) h.1) (torusDist_of_notMem_packet (p := q.val i) h.2)
  have zero : ‖(0:Phys)‖<a := by simpa
  obtain ⟨A,hA,eA⟩ := oneTag_model M l hl E.cell.green_eq g X Y X (δ/(l:ℝ)) ha hi
    (fun x hx q i => (geom x 0 hx zero q i).1) (fun x hx j t h => by
      have hc := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := a) sc (by linarith) j t h
      simpa only [greenProjection_add] using hc.ne_zero ha)
  obtain ⟨B,hB,eB⟩ := oneTag_model M l hl E.cell.green_eq g X Y Y (δ/(l:ℝ)) ha hi
    (fun y hy q i => (geom 0 y zero hy q i).2) (fun y hy j t h => by
      have hc := twoHole_nuclear_clearance M l hl (c := R) (x := y) (r := a) sR (by linarith) j t h
      simpa only [greenProjection_add] using hc.ne_zero ha)
  let U := ball (0:Phys × Phys) (a/4)
  have coords (z : Phys × Phys) (hz : z ∈ U) : ‖z.1‖<a/4 ∧ ‖z.2‖<a/4 :=
    max_lt_iff.mp (mem_ball_zero_iff.mp hz)
  have eq (z : Phys × Phys) : (Y+greenProjection S z.2)-(X+greenProjection S z.1) =
      Y-X+greenProjection S (z.2-z.1) := by rw [PhysicalBoundary.greenProjection_sub];abel
  have hP : ContDiffOn ℝ ∞ (fun z : Phys × Phys => twoHoleSelectedPairIncrement g X Y z.1 z.2) U := by
    have eq' : (fun z : Phys × Phys => twoHoleSelectedPairIncrement g X Y z.1 z.2) =
        fun z => g.value (Y-X+greenProjection S (z.2-z.1))-g.value (Y-X) := by
      funext z
      exact congrArg (fun t => g.value t-g.value (Y-X)) (eq z)
    rw [eq']
    apply ContDiffOn.sub _ contDiffOn_const
    apply lifted_green g _ (contDiff_snd.sub contDiff_fst)
    intro z hz
    rw [← eq]
    have xy := coords z hz
    have hpos : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have sep : 4*(δ/(l:ℝ)) ≤ dist X Y := by
      calc 4*(δ/(l:ℝ)) = (4*δ)/(l:ℝ) := by ring
           _ ≤ d/(l:ℝ) := div_le_div_of_nonneg_right (by linarith) hpos.le
           _ ≤ dist X Y := gap l hl ((le_max_left ..).trans large)
    have ex : dist (c+z.1) c ≤ a := by simpa [dist_eq_norm] using (show ‖z.1‖≤a by linarith [xy.1])
    have ey : dist (R+z.2) R ≤ a := by simpa [dist_eq_norm] using (show ‖z.2‖≤a by linarith [xy.2])
    have hc := packet_pair_clearance (disjoint_twoHolePacketSet ex ey fit fit sep)
    simpa only [greenProjection_add] using hc.ne_zero (show 0 < a+a by positivity)
  refine ⟨fun z => A z.1+B z.2+twoHoleSelectedPairIncrement g X Y z.1 z.2 • (1:C(K,ℝ)),?_,?_,?_⟩
  · exact ((hA.comp contDiff_fst.contDiffOn (fun z hz => mem_ball_zero_iff.mpr (coords z hz).1)).add
      (hB.comp contDiff_snd.contDiffOn (fun z hz => mem_ball_zero_iff.mpr (coords z hz).2))).add (hP.smul contDiffOn_const)
  · intro z hz q
    rw [E.twoHolePotentialIncrement_split]
    change A z.1 q+B z.2 q+_*1=_
    rw [eA _ (coords z hz).1,eB _ (coords z hz).2,mul_one]

  · intro z hz q d t ⟨i,hi⟩ ⟨j,hj⟩
    let f (x : Phys) := A x q
    let h (y : Phys) := B y q
    let P (w : Phys × Phys) := twoHoleSelectedPairIncrement g X Y w.1 w.2
    let π₁ := ContinuousLinearMap.fst ℝ Phys Phys
    let π₂ := ContinuousLinearMap.snd ℝ Phys Phys
    let ev : C(K,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
    have sf : ContDiffOn ℝ ∞ f (ball 0 (a/4)) := ev.contDiff.comp_contDiffOn hA
    have sh : ContDiffOn ℝ ∞ h (ball 0 (a/4)) := ev.contDiff.comp_contDiffOn hB
    have near : (fun w => E.twoHolePotentialIncrement hN g X Y w q.val) =ᶠ[𝓝 z] (f ∘ π₁ + h ∘ π₂) + P := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [E.twoHolePotentialIncrement_split]
      change _ = A w.1 q+B w.2 q+_
      rw [eA _ (coords w hw).1,eB _ (coords w hw).2]
    have h₁ : π₁ z ∈ ball 0 (a/4) := mem_ball_zero_iff.mpr (coords z hz).1
    have h₂ : π₂ z ∈ ball 0 (a/4) := mem_ball_zero_iff.mpr (coords z hz).2
    have d₁ : ContDiffAt ℝ d (f ∘ π₁) z := ((sf.contDiffAt (isOpen_ball.mem_nhds h₁)).comp z π₁.contDiff.contDiffAt).of_le (by simp)
    have d₂ : ContDiffAt ℝ d (h ∘ π₂) z := ((sh.contDiffAt (isOpen_ball.mem_nhds h₂)).comp z π₂.contDiff.contDiffAt).of_le (by simp)
    have dP : ContDiffAt ℝ d P z := (hP.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
    have d₁₂ : ContDiffAt ℝ d (f ∘ π₁ + h ∘ π₂) z := d₁.add d₂
    rw [(near.iteratedFDeriv ℝ d).eq_of_nhds,iteratedFDeriv_add_apply d₁₂ dP,iteratedFDeriv_add_apply d₁ d₂]
    simp only [add_apply,separated_coordinate_zero π₁ sf h₁ t i hi,
      separated_coordinate_zero π₂ sh h₂ t j hj,zero_add]
    rfl

end ThermalCrystals.Ground
