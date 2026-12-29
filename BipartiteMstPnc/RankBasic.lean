module

public import BipartiteMstPnc.Defs
public import BipartiteMstPnc.RankDefs

@[expose] public section
noncomputable section
open BipartiteMST
open scoped Classical
namespace RankMST

abbrev E (n : ℕ) := Fin n × Fin n
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
abbrev X (n : ℕ) := E n → ℝ
variable {n : ℕ}

def avg (F : X n → ℝ) : ℝ :=
  rankDraw n F (Finset.univ : Finset (E n)).card Finset.univ Eq (fun _ => 0)

def total (x : X n) : ℝ := ∑ e, x e

def distinct (x : X n) : ℝ :=
  ∑ e, ∑ f, if e ≠ f then x e * x f else 0

def adj (e f : E n) : Prop := e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2)

def phi (x : X n) : ℝ :=
  ∑ e, ∑ f, if adj e f then x e * x f else 0

def bump (x : X n) (e : E n) : X n := fun f => x f + if f = e then 1 else 0

def row (x : X n) (u : Fin n) : ℝ := ∑ v, x (u,v)
def col (x : X n) (v : Fin n) : ℝ := ∑ u, x (u,v)

def delta (x : X n) (e : E n) : ℝ := 2 * (row x e.1 + col x e.2)

def fiber {k : ℕ} (L : Fin n → Fin k) (i : Fin k) (f : Fin n → ℝ) : ℝ :=
  ∑ u, if L u = i then f u else 0

def conn {k : ℕ} (L R : Fin n → Fin k) (u v : Vertex n) : Prop :=
  Sum.elim L R u = Sum.elim L R v

def joined (C : Vertex n → Vertex n → Prop) (e : E n) (u v : Vertex n) : Prop :=
  C u v ∨ C u (.inl e.1) ∧ C v (.inr e.2) ∨ C u (.inr e.2) ∧ C v (.inl e.1)

structure Inv (S : BipState n n) (L R : Fin n → Fin S.k) (P : Finset (E n)) (x : X n) : Prop where
  left : ∀ i, fiber L i (fun _ => 1) = (S.a i : ℝ)
  right : ∀ i, fiber R i (fun _ => 1) = (S.b i : ℝ)
  rows : ∀ i, fiber L i (row x) = (S.a i : ℝ) + S.b i - 1
  cols : ∀ i, fiber R i (col x) = (S.a i : ℝ) + S.b i - 1
  unseen : ∀ e : E n, L e.1 ≠ R e.2 → e ∈ P
  empty : ∀ e ∈ P, x e = 0
  binary : ∀ e, x e * x e = x e

end RankMST
