import ThermalCrystals.Defs

/-!
# Exact neutrality of a finite crystal motif

This module formalizes the scalar charge-count identity. All sums are over finite
types, so their summability is automatic. Electron positions are arbitrary; in particular,
no disjointness or noncollision hypothesis is used.
-/

noncomputable section

namespace ThermalCrystals

/-- Two physical points represent the same site modulo the Bravais lattice `Λ`. -/
def ModuloLattice (Λ : Lattice) (x y : Phys) : Prop :=
  ∃ n : Fin 3 → ℤ, y = x + Λ.A.mulVec (fun i => (n i : ℝ))

/-- A nonempty finite motif with distinct sites modulo `Λ`, positive real site charges,
and positive integer total charge `q`. -/
structure NeutralMotif (Λ : Lattice) where
  Site : Type
  [fintypeSite : Fintype Site]
  [nonemptySite : Nonempty Site]
  site : Site → Phys
  site_distinct : ∀ ⦃a b : Site⦄, a ≠ b → ¬ ModuloLattice Λ (site a) (site b)
  charge : Site → ℝ
  charge_pos : ∀ a, 0 < charge a
  q : ℕ
  q_pos : 0 < q
  charge_sum : (q : ℝ) = ∑ a, charge a

namespace NeutralMotif

variable {Λ : Lattice} (M : NeutralMotif Λ)

local instance : Fintype M.Site := M.fintypeSite
local instance : Nonempty M.Site := M.nonemptySite

/-- The nuclear position at cell `j` and motif site `a` in the `L`-supercell. -/
def nuclearPosition (L : ℕ) (j : Fin 3 → Fin L) (a : M.Site) : Phys :=
  WithLp.toLp 2 (fun i => M.site a i + (Λ.A.mulVec (fun k => ((j k : ℕ) : ℝ))) i)

/-- Total positive nuclear charge, summed over the `(Fin L)³` cells and then the motif. -/
def supercellCharge (L : ℕ) : ℝ :=
  ∑ _j : Fin 3 → Fin L, (∑ a, M.charge a)

/-- Exact positive charge of every nonempty supercell. -/
theorem supercell_charge_eq {L : ℕ} (_hL : 1 ≤ L) :
    supercellCharge M L = ((M.q * L ^ 3 : ℕ) : ℝ) := by
  simp only [supercellCharge, ← M.charge_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- The standard cubic lattice, used by the concrete probes. -/
def probeLattice : Lattice where
  A := 1
  det_ne_zero := by simp

/-- Two sites at `0` and `(1/2, 0, 0)`, each of charge `1/2`, in the standard cubic
lattice. Their total charge is the positive integer `1`. -/
def halfChargeMotif : NeutralMotif probeLattice where
  Site := Fin 2
  site := fun a => WithLp.toLp 2 (fun i =>
    if a = 0 then 0 else if i = 0 then (1 : ℝ) / 2 else 0)
  site_distinct := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · rintro ⟨n, hn⟩
      have h0 := congrFun hn 0
      norm_num [probeLattice] at h0
      have hreal : (2 : ℝ) * (n 0 : ℝ) = 1 := by linarith
      have hint : 2 * n 0 = 1 := by exact_mod_cast hreal
      omega
    · rintro ⟨n, hn⟩
      have h0 := congrFun hn 0
      norm_num [probeLattice] at h0
      have hreal : (2 : ℝ) * (n 0 : ℝ) = -1 := by linarith
      have hint : 2 * n 0 = -1 := by exact_mod_cast hreal
      omega
    · exact (hab rfl).elim
  charge := fun _ => (1 : ℝ) / 2
  charge_pos := by intro a; norm_num
  q := 1
  q_pos := by omega
  charge_sum := by norm_num [Fin.sum_univ_two]

end NeutralMotif

end ThermalCrystals
