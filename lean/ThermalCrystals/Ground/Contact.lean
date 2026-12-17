import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.Ground.ZeroTemperatureAssembly

/-!
# The contact step of the zero-temperature statement

The contact step proves, for a fixed separated
clamped neutral motif at fixed spacing, that no physical ground sequence can have
`n_j(c) → 0` at any fixed point `c` of the primitive cell, nuclear (`Z = Z_s`) or
interstitial (`Z = 0`). `GroundContactAt M c` is that statement on the actual objects:
`GroundCell` ensembles of the conducting-Ewald supercell Hamiltonian, every admissible
ensemble at every size `l ≥ L₀`, and the continuous physical density of
`GroundCell.IsDensity`. `groundContactAt_iff` shows it is exactly the sequential
"no bad sequence at `c`" form that the paper argument refutes.

Proved here, without any further input:

* `floors_of_contact`: contact at every centre gives the floor premises `hnuc` and `hint`
  for every physical ground sequence, with `sites` the image of the
  motif. No compactness is used: `hnuc` takes the minimum over the
  finitely many sites, `hint` is pointwise.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- The motif sites in reduced primitive coordinates: the set `sites` of the assembly. -/
def motifSites (M : NeutralMotif Λ) : Set Cell :=
  Set.range fun a : M.Site => toCell (toCoord Λ (M.site a))

theorem motifSites_finite (M : NeutralMotif Λ) : (motifSites M).Finite := by
  have := M.fintypeSite
  exact Set.finite_range _

/-- **Contact at one centre.** At the fixed point `c` of the primitive cell, the physical ground
density is bounded below by one constant `b > 0` for every admissible ground ensemble at
every supercell size `l ≥ L₀`. For `c ∈ motifSites M` this is the nuclear case
(`Z = Z_s`), otherwise the interstitial case (`Z = 0`); one
argument treats both. -/
def GroundContactAt (M : NeutralMotif Λ) (c : Cell) : Prop :=
  ∃ b > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → b ≤ u c

/-- **Contact.** Contact at every centre of the primitive cell. -/
def GroundContact (M : NeutralMotif Λ) : Prop := ∀ c : Cell, GroundContactAt M c

/-- Uniform `H²` bound on the physical ground densities for all large sizes, in the form of
`hu_h2` (this is the zero-temperature regularity premise, not part of contact). -/
def GroundUniformH2 (M : NeutralMotif Λ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u →
      eLpNorm u 2 μcell ≤ ENNReal.ofReal C ∧
        ∃ g, IsLaplacian Λ u g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C

/-- Contact at `c` is exactly the impossibility of a physical ground sequence whose density
at `c` tends to zero. This is the form that the contact argument refutes. -/
theorem groundContactAt_iff (M : NeutralMotif Λ) (c : Cell) :
    GroundContactAt M c ↔
      ∀ G : GroundSequence M, ¬ Tendsto (fun j => G.density j c) atTop (𝓝 0) := by
  constructor
  · rintro ⟨b, hb, L₀, h⟩ G hG
    have hev : ∀ᶠ j in atTop, b ≤ G.density j c :=
      (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj =>
        h _ _ hj (G.ensemble j) _ (G.isDensity j)
    have := ge_of_tendsto hG hev
    linarith
  · intro h
    by_contra hn
    simp only [GroundContactAt, not_exists, not_and, not_forall, not_le] at hn
    have pick (j : ℕ) := hn (1 / ((j : ℝ) + 1)) (by positivity) j
    choose l hl hj E u hu hlt using pick
    let G : GroundSequence M :=
      { size := l
        size_pos := hl
        size_tendsto := tendsto_atTop_mono hj tendsto_id
        ensemble := E
        density := u
        isDensity := hu }
    apply h G
    apply squeeze_zero (fun j => (hu j).2.1 c) (fun j => (hlt j).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Contact on a finite set of centres holds with one constant and one size threshold. -/
theorem contact_finset (M : NeutralMotif Λ) (s : Finset Cell)
    (h : ∀ c ∈ s, GroundContactAt M c) :
    ∃ a > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → ∀ c ∈ s, a ≤ u c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, fun _ _ _ _ _ _ c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert c s _ ih =>
    obtain ⟨a, ha, L, hL⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨b, hb, K, hK⟩ := h c (Finset.mem_insert_self c s)
    refine ⟨min a b, lt_min ha hb, max L K, fun l hl hle E u hu x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (min_le_right _ _).trans (hK l hl (le_of_max_le_right hle) E u hu)
    · exact (min_le_left _ _).trans (hL l hl (le_of_max_le_left hle) E u hu x hx)

/-- Contact at every centre gives both floor premises (`hnuc`, `hint`) for a
physical ground sequence, with `sites` the motif image. Only finitely many sites enter
`hnuc`; `hint` is pointwise. No regularity is used. -/
theorem floors_of_contact (M : NeutralMotif Λ) (G : GroundSequence M) (hc : GroundContact M) :
    (∃ a > (0 : ℝ), ∀ᶠ j in atTop, ∀ x ∈ motifSites M, a ≤ G.density j x) ∧
      (∀ x ∉ motifSites M, ∃ b > (0 : ℝ), ∀ᶠ j in atTop, b ≤ G.density j x) := by
  constructor
  · obtain ⟨a, ha, L₀, h⟩ := contact_finset M (motifSites_finite M).toFinset
      fun c _ => hc c
    exact ⟨a, ha, (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj x hx =>
      h _ _ hj (G.ensemble j) _ (G.isDensity j) x ((motifSites_finite M).mem_toFinset.mpr hx)⟩
  · intro x _
    obtain ⟨b, hb, L₀, h⟩ := hc x
    exact ⟨b, hb, (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj =>
      h _ _ hj (G.ensemble j) _ (G.isDensity j)⟩

end ThermalCrystals.Ground
