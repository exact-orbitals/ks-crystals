import ThermalCrystals.Ground.ColdPhysicalSeed
import ThermalCrystals.Ground.ColdSeedRead
import ThermalCrystals.Ground.ColdSignedCountGate
import ThermalCrystals.Ground.ColdRootData
import ThermalCrystals.Ground.ColdOrderedChart
import ThermalCrystals.Ground.ColdOrderedSeed
import ThermalCrystals.Ground.ColdMeasuredSeed
import ThermalCrystals.Ground.ColdFieldChart
import ThermalCrystals.Ground.ColdWideChart
import ThermalCrystals.Ground.PhysicalSecondTagValue

/-! # Weighted charts at each degree

The sharp tail supplies the fine seed. A tail at quarter width fixes
one observation offset for the sources and both kinetic readings.
Every first-level weight uses the same geometry, threshold and cap.
The next gain reads that same family at half width.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic LiftRegularity GroundCell ShellRates
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

/-- The selected weight and full count share one cap in both gains. -/
private abbrev commonCapLoss {n : ℕ} (r D : ℝ) (η : Cutoff 3) (χ : Cutoff n)
    (v : List (Fin n)) : ℝ :=
  let x := topZeroBoxCost χ η |D| v
  |Real.sqrt r| * (x + x)

/-- Choose the ordered seed window before the smear. The upper bound u
keeps the kinetic ball of radius b inside the chart at half width. -/
private structure FirstGainData (d : ℕ) (r₀ s₀ u : ℝ) extends OrderedSeedWindow d where
  radius_pos : 0 < radius
  half_le_r : radius/2 ≤ r₀
  half_le_s : radius/2 ≤ s₀
  ρ₀ : ℝ
  smear_pos : 0 < ρ₀
  o : ℝ
  offset_pos : 0 < o
  radius_le_b : radius ≤ b
  b_le_u : b ≤ u
  support_α : tsupport (⇑α) ⊆ ball 0 b
  support_β : tsupport (⇑β) ⊆ ball 0 b

/-- Both gains use the fine seed and measured sources. The first also reads
the incoming modes from the quarter-width tail at the same offset. -/
private theorem cellData {d : ℕ} (h2B : twoHole_conormal_tail_2B_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (q : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c q r₀ s₀) (ε : ℝ)
    (he : 0 < ε) (gap : ε < 1/2) :
    let R := crystalNucleus M q
    let Z := centreCharge M c
    let ζ := centreCharge M R
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ u > (0:ℝ),
    ∃ cfg : FirstGainData d r₀ s₀ u,
    ∀ (μ : NeutralSmear) {ρ : ℝ}, GreenSmear ρ μ.profile → ρ ≤ cfg.ρ₀ →
    ∃ N : ℕ, ∃ D G : ℝ,
      (∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
        (i : Fin (2*d+1)),
        ∃ cell : OrderedSeedCell cfg.toOrderedSeedWindow c R δ D E hn i,
        ∀ wt : TwoHoleWeightW1, ∃ Y₁ : List (Fin (2*d+3)) → List (Fin 3) →
            PartialWaveSpace d × Phys → ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2),
          IsMixedSobolevJet (d+1) 2 Y₁ ∧ mixedJetNormSq Y₁ (d+1) 2 ≤ G^2 ∧
          (fun z => E.twoHolePhysicalSmoothMask c R (2*δ)
            (E.twoHolePhysicalSmoothMask c R δ
              (E.twoHoleWeightW1Mul μ c R Z ζ (cfg.o+ρ) wt (cell.Y [] [] z)))) =ᵐ[
                volume.restrict (ball (0 : PartialWaveSpace d × Phys) cfg.L)] Y₁ [] []) ∧
      ∃ rB sB Csh CB : ℝ, cfg.b < min rB 1 / 4 ∧ cfg.b < sB ∧ 0 ≤ CB ∧
        ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3),
          TwoHoleTailCell M c R Z ζ d (d+1) 1 (ε/2) (δ/4) rB sB cfg.o μ ρ Csh CB l hl E hn := by
  intro R Z ζ
  have charge : ζ = M.charge q.1 := centreCharge_crystalNucleus M q
  obtain ⟨δt, pt, tail⟩ := twoHole_conormal_tail_2B_statement_iff.mp h2B M c q r₀ s₀ hc
    d (d+1) 1 (ε/2) zero_le_one (half_pos he) ((half_lt_self he).trans gap)
  obtain ⟨δg, pg, data⟩ := physicalRootDataAt h2B M c q hc d he gap
  obtain ⟨δf, pf, fields⟩ := exists_physical_secondTagFields M hc.ne_centre.symm
  refine ⟨min δt (min δg δf), lt_min pt (lt_min pg pf), ?_⟩
  intro δ hδ small u hu
  obtain ⟨dt, dg, df⟩ : δ ≤ δt ∧ δ ≤ δg ∧ δ ≤ δf := by simpa only [le_min_iff] using small
  obtain ⟨r, pr, rr, s, ps, ss, ρt, ht, oₜ, _, cells⟩ := tail δ hδ dt
  obtain ⟨t, pos, ρg, hg, o, ho, rB, hrB, sB, hsB, source⟩ := data δ hδ dg
  obtain ⟨a, ha, C₀, _, D₀, hD₀, K, hK, Nf, form⟩ :=
    fields (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans df)
  obtain ⟨rfit, hfit, Nd, fit⟩ := twoHole_lift_geometry Λ hc.ne_centre hc.r₀_pos hδ
  let m := min (min (min r 1 / 4) s) (min (min (min rB 1 / 4) sB) (min rfit u))
  have hm : 0 < m := lt_min (lt_min (div_pos (lt_min pr zero_lt_one) (by norm_num)) ps)
    (lt_min (lt_min (div_pos (lt_min hrB zero_lt_one) (by norm_num)) hsB) (lt_min hfit hu))
  let b := m/2
  have hb : 0 < b := half_pos hm
  obtain ⟨⟨br, bs⟩, ⟨brB, bsB⟩, bd, bu⟩ :
      (b < min r 1 / 4 ∧ b < s) ∧ (b < min rB 1 / 4 ∧ b < sB) ∧ b < rfit ∧ b < u := by
    simpa only [m, lt_min_iff] using half_lt_self hm
  let L := min t (min a (b/8))
  have hL : 0 < L := lt_min pos (lt_min ha (by positivity))
  obtain ⟨lt₀, la, pad⟩ : L ≤ t ∧ L ≤ a ∧ L ≤ b/8 := by
    simpa only [le_min_iff] using (show L ≤ min t (min a (b/8)) from le_rfl)
  have lb : L ≤ b := by linarith only [pad, hb]
  let radius := L/4
  have hp : 0 < radius := div_pos hL (by norm_num)
  have pb : radius ≤ b := (div_le_self hL.le (by norm_num : (1:ℝ) ≤ 4)).trans lb
  obtain ⟨outer, inside, _, ay, _⟩ := paddedWindows (n := 2*d+3) hL
    (show 4*L ≤ b/2 by linarith only [pad])
  obtain ⟨win, _, sx, sy, flat⟩ := paddedWindows (n := 2*d+3) hp
    (show 4*radius ≤ L by unfold radius; linarith only [hL])
  let α := outer.χ
  let β := outer.η
  have ax := outer.inside.trans inside
  have ax' := ax.trans (ball_subset_ball (half_le_self hb.le))
  have ay' := ay.trans (ball_subset_ball (half_le_self hb.le))
  have xr : radius/2 ≤ r₀ := by linarith only [pb, hp, br, min_le_left r (1:ℝ), rr]
  have ys : radius/2 ≤ s₀ := by linarith only [pb, hp, bs, ss]
  let cfg : FirstGainData d r₀ s₀ u :=
    { toOrderedSeedWindow :=
        { radius := radius, b := b, L := L, a := a, C₀ := C₀, D₀ := D₀, K := K
          win := win, α := α, β := β
          L_pos := hL, L_le_b := lb, L_le_a := la, one_le_D₀ := hD₀, K_nonneg := hK
          flat := flat, support_ξ := sx, support_η := sy
          α_one := outer.x_one, β_one := outer.y_one }
      radius_pos := hp, half_le_r := xr, half_le_s := ys
      ρ₀ := min ρt ρg, smear_pos := lt_min ht hg, o := o, offset_pos := ho
      radius_le_b := pb, b_le_u := bu.le, support_α := ax', support_β := ay' }
  refine ⟨cfg, ?_⟩
  intro μ ρ hμ hρ
  obtain ⟨ρ₁, ρ₂⟩ := le_min_iff.mp hρ
  obtain ⟨Csh, _, Nt, C, hC, family⟩ := cells μ hμ ρ₁
  obtain ⟨Ng, G, _, CshB, CB, hCB, retained⟩ := source L hL lt₀ μ hμ ρ₂
  obtain ⟨D, _, sharp⟩ := sharpSeed d Z hb br bs hC he gap
  refine ⟨max (max Nt Ng) (max Nf Nd), D, G, ?_, rB, sB, CshB, CB, brB, bsB, hCB, ?_⟩
  · intro l late hl E hn i
    obtain ⟨⟨jt, jg⟩, jf, jd⟩ : (Nt ≤ l ∧ Ng ≤ l) ∧ Nf ≤ l ∧ Nd ≤ l := by
      simpa only [max_le_iff] using late
    have cell : TwoHoleTailCell M c R Z ζ d (d+1) 1 (ε/2) δ r s oₜ μ ρ
        Csh C l hl E hn := by
      rw [charge]
      exact family l jt hl E hn
    let g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green := Exists.choose cell
    obtain ⟨Q, ⟨F⟩⟩ := form l hl jf E (Nat.sub_add_cancel hn).symm g
    obtain ⟨⟨geom⟩, rows⟩ := (retained l jg hl E hn).2 g
    obtain ⟨Y, ext, _, weights⟩ := rows d le_rfl i
    obtain ⟨U, fine, seeds⟩ := sharp E hμ cell (fit l hl jd b bd.le).1 d le_rfl i
    obtain ⟨seed⟩ := seeds g C₀ Q α β ax ay
    exact ⟨⟨g, Q, geom, F, Y, U, ext, fine, seed⟩, weights⟩
  · intro l late hl E hn
    exact (retained l (max_le_iff.mp (max_le_iff.mp late).1).2 hl E hn).1

/-- At each degree a single threshold, cap and observation radius
work for all first-level weights through X order d+2. -/
theorem uniformWeightGain {d : ℕ} (h2B : twoHole_conormal_tail_2B_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (q : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c q r₀ s₀) (ε : ℝ)
    (he : 0 < ε) (gap : ε < 1/2) :
    let R := crystalNucleus M q
    let Z := centreCharge M c
    let ζ : ℝ := M.charge q.1
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ x > (0:ℝ), x ≤ r₀ ∧ ∃ y > (0:ℝ), y ≤ s₀ ∧
    ∃ ρ₀ > (0:ℝ), ∃ o > (0:ℝ), ∀ (μ : NeutralSmear) {ρ : ℝ},
      GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ l ≥ N,
    ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (i : Fin (2*d+1)),
      ∀ wt : TwoHoleWeightW1, ∃ V, TopZeroChartJet (d := d) (d+2) C x y (fun z =>
        E.twoHolePhysicalSmoothMask c R (2*δ)
          (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt
            (E.twoHoleLiftedMode hn c R Z ζ d i z))) V := by
  intro R Z ζ
  obtain ⟨δ₀, hδ₀, run⟩ := cellData (d := d) h2B M c q r₀ s₀ hc ε he gap
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ small
  obtain ⟨cfg, cells⟩ := run δ hδ small 1 zero_lt_one
  refine ⟨cfg.radius/2, half_pos cfg.radius_pos, cfg.half_le_r, cfg.radius/2, half_pos cfg.radius_pos, cfg.half_le_s,
    cfg.ρ₀, cfg.smear_pos, cfg.o, cfg.offset_pos, ?_⟩
  intro μ ρ hμ hρ
  obtain ⟨N, D, G, family, rB, sB, Csh, CB, brB, bsB, hCB, tails⟩ := cells μ hμ hρ
  have hb : 0 < cfg.b := cfg.radius_pos.trans_le cfg.radius_le_b
  obtain ⟨D', _, modes⟩ := incomingAt d Z hb brB bsB hCB he gap
  obtain ⟨rI, _, Nk, gates⟩ := physicalWeightGate M μ hμ (cfg.o+ρ) hδ
  obtain ⟨cost, law⟩ := physicalWeightOrderedSeed (d := d) (p := d) (by omega)
    M c R μ hμ cfg.o G D D' (commonCapLoss rI D' cfg.win.η) hδ cfg.toOrderedSeedWindow
  refine ⟨max N Nk, chartRowsBound (d+1) cfg.win D' cost, Real.sqrt_nonneg _, ?_⟩
  intro l late hl E hn i
  obtain ⟨jc, jk⟩ := max_le_iff.mp late
  obtain ⟨cell, weights⟩ := family l jc hl E hn i
  let z := centreCharge M R
  have charge : z = ζ := centreCharge_crystalNucleus M q
  let B := E.twoHoleWeightW1Mul μ c R Z z (cfg.o+ρ)
  let J := E.twoHolePhysicalSmoothMask c R δ
  let T := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
  let I := cell.Q.evaluation.restrictScalars ℝ
  let X := cell.F.varyingValue (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
  let Jr := J.restrictScalars ℝ
  let A := fun wt => (J.comp (B wt)).restrictScalars ℝ
  have pick := modes E hδ hμ (tails l jc hl E hn) 0 (by decide) (by ring) d le_rfl i
  choose W jets using pick
  have read (wt : TwoHoleWeightW1) := readSeed (d := d) (D' := D') (W := W wt)
    I (A wt) Jr cfg.α cfg.β cfg.support_α cfg.support_β cell.fine (jets wt).1 cell.seed
  have count := (jets .countOne).1
  intro wt
  obtain ⟨wide, tight, radial⟩ := jets wt
  obtain ⟨Y₁, jet, cap, eq⟩ := weights wt
  obtain ⟨P, inj, obs, paid⟩ := gates l jk hl E c R Z z wt cell.F
    (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
  have measured := measuredSeedRows Jr T (A wt) (A .countOne) rI
    (physicalMask_norm_le E c R (2*δ))
    (I := I) (X := X) (α := cfg.α) (β := cfg.β) (f := cell.U [] []) (s := cell.seed)
    P obs paid (E.m1_gate_actions μ hμ c R Z z (cfg.o+ρ) hδ wt)
    cfg.win.η (O := ball 0 cfg.L) isOpen_ball cfg.β_one cfg.support_η
    (p := d+1) (U := W wt) (V := W .countOne) (C := D') (D := D')
    wide.1 wide.2.1 count.1 count.2.1 (read wt) (read .countOne)
  have order := Nat.le_succ d
  have paidRows := law wt cell Y₁
    (jet.of_le order le_rfl) ((mixedJetNormSq_mono Y₁ order le_rfl).trans cap) eq
    (W wt) wide.1 wide.2.1 P inj measured.1 (read wt) measured.2
  rw [← charge]
  exact retainedChart (d := d) (U := W wt) cfg.win cfg.radius_le_b T tight radial cost paidRows

/-- Keep the same rows when using the seed reader. -/
private theorem retainedWide {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r s b D : ℝ} {f : PartialWaveSpace d × Phys → H}
    {W : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (wide : TopZeroChartJet (d := d) (d+2) D r s f W) (br : b ≤ r) (bs : b ≤ s) :
    G1RetainedModeJet (d := d) b D f W := by
  have order : d+1 ≤ d+2 := Nat.le_succ _
  refine ⟨wide.1.of_le order le_rfl,
    (mixedJetNormSq_mono W order le_rfl).trans wide.2.1, ?_⟩
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [wide.2.2.2] with z hz h
  obtain ⟨x, y⟩ := mem_chart_of_mem_ball (d := d) br bs h
  exact hz x y

/-- X order d+3 for all first-level weights on one common chart.
The two half-width readings already have a common cap, and the source
and mode can both be restricted to the smaller observation offset. -/
theorem uniformDegreeLift (h2B : twoHole_conormal_tail_2B_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (q : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c q r₀ s₀) (d : ℕ) (ε : ℝ)
    (he : 0 < ε) (gap : ε < 1/2) :
    let R := crystalNucleus M q
    let Z := centreCharge M c
    let ζ : ℝ := M.charge q.1
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ x > (0:ℝ), x ≤ r₀ ∧ ∃ y > (0:ℝ), y ≤ s₀ ∧
    ∃ ρ₀ > (0:ℝ), ∃ o > (0:ℝ), ∀ (μ : NeutralSmear) {ρ : ℝ},
      GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ l ≥ N,
    ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (i : Fin (2*d+1)),
      ∀ wt : TwoHoleWeightW1, ∃ V, TopZeroChartJet (d := d) (d+3) C x y (fun z =>
        E.twoHolePhysicalSmoothMask c R (2*δ)
          (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt
            (E.twoHoleLiftedMode hn c R Z ζ d i z))) V := by
  intro R Z ζ
  obtain ⟨d₀, hd, run⟩ := cellData (d := d) h2B M c q r₀ s₀ hc ε he gap
  obtain ⟨dw, hw, chart⟩ := uniformWeightGain (d := d) h2B M c q r₀ s₀ hc ε he gap
  refine ⟨min d₀ dw, lt_min hd hw, ?_⟩
  intro δ hδ small
  obtain ⟨dd, ddw⟩ := le_min_iff.mp small
  obtain ⟨r, hr, _, s, hs, _, ρw, hρw, o₂, ho₂, wideCells⟩ :=
    chart (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans ddw)
  obtain ⟨cfg, cells⟩ := run δ hδ dd (min r s) (lt_min hr hs)
  obtain ⟨br, bs⟩ := le_min_iff.mp cfg.b_le_u
  let o := min cfg.o o₂
  refine ⟨cfg.radius/2, half_pos cfg.radius_pos, cfg.half_le_r, cfg.radius/2, half_pos cfg.radius_pos, cfg.half_le_s,
    min cfg.ρ₀ ρw, lt_min cfg.smear_pos hρw, o, lt_min cfg.offset_pos ho₂, ?_⟩
  intro μ ρ hμ hρ
  obtain ⟨ρc, ρw'⟩ := le_min_iff.mp hρ
  obtain ⟨N, D, G, family, _⟩ := cells μ hμ ρc
  obtain ⟨Nw, D₂, _, modes⟩ := wideCells μ hμ ρw'
  obtain ⟨rI, _, Nk, gates⟩ := physicalWeightGate M μ hμ (o+ρ) hδ
  obtain ⟨cost, law⟩ := physicalWeightOrderedSeed (d := d) (p := d+1) (by omega)
    M c R μ hμ o G D D₂ (commonCapLoss rI D₂ cfg.win.η) hδ cfg.toOrderedSeedWindow
  refine ⟨max N (max Nw Nk), chartRowsBound (d+2) cfg.win D₂ cost, Real.sqrt_nonneg _, ?_⟩
  intro l late hl E hn i
  obtain ⟨jc, jw, jk⟩ : N ≤ l ∧ Nw ≤ l ∧ Nk ≤ l := by simpa only [max_le_iff] using late
  obtain ⟨cell, weights⟩ := family l jc hl E hn i
  let z := centreCharge M R
  have charge : z = ζ := centreCharge_crystalNucleus M q
  let f := E.twoHoleLiftedMode hn c R Z z d i
  let J := E.twoHolePhysicalSmoothMask c R δ
  let T := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
  let I := cell.Q.evaluation.restrictScalars ℝ
  let X := cell.F.varyingValue (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
  let Jr := J.restrictScalars ℝ
  let A := fun wt => (J.comp (E.twoHoleWeightW1Mul μ c R Z z (o+ρ) wt)).restrictScalars ℝ
  -- Both readings use the same physical mode, cutoffs, and seed.
  have raw := modes l jw hl E hn i
  rw [show 2*(δ/2) = δ by ring, ← centreCharge_crystalNucleus M q] at raw
  choose W charts using fun wt => (raw wt).elim fun _ jet =>
    wideWeightChart (d := d) (p := d+2) E μ hμ c R Z z hδ (min_le_right cfg.o o₂) wt f jet
  have read (wt : TwoHoleWeightW1) := readSeed (d := d) (D' := D₂) (W := W wt)
    I (A wt) Jr cfg.α cfg.β cfg.support_α cfg.support_β cell.fine
    (retainedWide (d := d) (charts wt).1 br bs) cell.seed
  have count := (charts .countOne).1
  intro wt
  obtain ⟨wide, tight⟩ := charts wt
  -- Restrict the external source using the very same smear.
  obtain ⟨Y₁, jet, cap, eq⟩ := weights wt
  obtain ⟨B, hB, act⟩ := weightRadiusContraction E μ hμ c R Z z
    (show o+ρ ≤ cfg.o+ρ from add_le_add (min_le_left cfg.o o₂) le_rfl) wt
  have old : G1RetainedModeJet (d := d) cfg.L G
      (fun t => T (J (E.twoHoleWeightW1Mul μ c R Z z (cfg.o+ρ) wt (cell.Y [] [] t)))) Y₁ :=
    ⟨jet, cap, eq.symm⟩
  -- Under the 2δ mask, drop the inner δ mask on both sides of the radius change.
  have collapse (v) : T (J v) = T v :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl v
  have source := contract old B hB (g := fun t => T (A wt (cell.Y [] [] t))) (fun t =>
    (congrArg B (collapse _)).trans ((act (2*δ) (cell.Y [] [] t)).trans (collapse _).symm))
  obtain ⟨P, inj, obs, paid⟩ := gates l jk hl E c R Z z wt cell.F
    (cell.geom.radius.trans_le cfg.L_le_a) cfg.one_le_D₀
  have measured := measuredSeedRows Jr T (A wt) (A .countOne) rI
    (physicalMask_norm_le E c R (2*δ))
    (I := I) (X := X) (α := cfg.α) (β := cfg.β) (f := cell.U [] []) (s := cell.seed)
    P obs paid (E.m1_gate_actions μ hμ c R Z z (o+ρ) hδ wt)
    cfg.win.η (O := ball 0 cfg.L) isOpen_ball cfg.β_one cfg.support_η
    (p := d+2) (U := W wt) (V := W .countOne) (C := D₂) (D := D₂)
    wide.1 wide.2.1 count.1 count.2.1 (read wt) (read .countOne)
  have rows := law wt cell (fun w v t => B (Y₁ w v t))
    source.1 source.2.1 (retainedValue source) (W wt) wide.1 wide.2.1 P inj measured.1 (read wt) measured.2
  rw [← charge]
  exact orderedChart (d := d) (p := d+1) cfg.win
    (cfg.radius_le_b.trans br) (cfg.radius_le_b.trans bs) tight cost rows

end ThermalCrystals.Ground.ColdGain
