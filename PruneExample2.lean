module

public import PruneCertificates

@[expose] public section

/-! All 10 simplex vertices at r = 2. Sparse witnesses from ProjectionWitnesses.py.
Each integer margin and row prescription is verified by kernel reduction. -/
namespace Primrose.Pruning
namespace Example2

def cert0_0 : Certificate 2 :=
  [(.inl (.inl (some 0,0)),4),
   (.inl (.inl (some 1,0)),1),
   (.inl (.inl (some 3,2)),1),
   (.inl (.inl (some 4,2)),4),
   (.inl (.inl (none,1)),5),
   (.inl (.inr (.inl (some 0,2))),1),
   (.inl (.inr (.inl (some 1,0))),2),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 2,1))),2),
   (.inl (.inr (.inl (some 2,2))),3),
   (.inl (.inr (.inl (some 3,0))),3),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 4,1))),1),
   (.inl (.inr (.inr (0,2))),5),
   (.inr (.inl 0),5)]

lemma v0_0 : Pi.single (.inl 0 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert0_0 (by decide) (by decide) (by decide)

def cert0_1 : Certificate 2 :=
  [(.inl (.inl (some 0,1)),1),
   (.inl (.inl (some 1,1)),3),
   (.inl (.inl (some 3,2)),1),
   (.inl (.inl (some 4,1)),1),
   (.inl (.inl (some 4,2)),4),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,0))),2),
   (.inl (.inr (.inl (some 0,1))),2),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 2,0))),3),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 3,2))),4),
   (.inl (.inr (.inr (0,0))),3),
   (.inl (.inr (.inr (0,2))),2),
   (.inr (.inl 1),5)]

lemma v0_1 : Pi.single (.inl 1 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert0_1 (by decide) (by decide) (by decide)

def cert0_2 : Certificate 2 :=
  [(.inl (.inl (some 0,1)),1),
   (.inl (.inl (some 0,2)),2),
   (.inl (.inl (some 1,1)),3),
   (.inl (.inl (some 3,1)),1),
   (.inl (.inl (some 4,2)),3),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 0,2))),1),
   (.inl (.inr (.inl (some 1,2))),2),
   (.inl (.inr (.inl (some 2,1))),4),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 3,0))),3),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 4,0))),2),
   (.inl (.inr (.inr (0,1))),1),
   (.inl (.inr (.inr (0,4))),4),
   (.inr (.inl 2),5)]

lemma v0_2 : Pi.single (.inl 2 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert0_2 (by decide) (by decide) (by decide)

def cert0_3 : Certificate 2 :=
  [(.inl (.inl (some 0,2)),1),
   (.inl (.inl (some 2,2)),4),
   (.inl (.inl (some 4,1)),5),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,0))),1),
   (.inl (.inr (.inl (some 0,1))),2),
   (.inl (.inr (.inl (some 0,2))),1),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 1,2))),3),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 3,0))),4),
   (.inl (.inr (.inl (some 3,1))),1),
   (.inl (.inr (.inr (0,2))),4),
   (.inl (.inr (.inr (0,4))),1),
   (.inr (.inl 3),5)]

lemma v0_3 : Pi.single (.inl 3 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert0_3 (by decide) (by decide) (by decide)

def cert0_4 : Certificate 2 :=
  [(.inl (.inl (some 0,1)),1),
   (.inl (.inl (some 2,2)),4),
   (.inl (.inl (some 3,1)),1),
   (.inl (.inl (some 4,1)),3),
   (.inl (.inl (some 4,2)),1),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,1))),2),
   (.inl (.inr (.inl (some 0,2))),2),
   (.inl (.inr (.inl (some 1,0))),4),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 2,0))),1),
   (.inl (.inr (.inl (some 3,1))),3),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 4,2))),1),
   (.inl (.inr (.inr (0,0))),2),
   (.inl (.inr (.inr (0,1))),3),
   (.inr (.inl 4),5)]

lemma v0_4 : Pi.single (.inl 4 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert0_4 (by decide) (by decide) (by decide)

def cert1_0 : Certificate 2 :=
  [(.inl (.inl (some 0,1)),2),
   (.inl (.inl (some 2,2)),2),
   (.inl (.inl (some 3,2)),2),
   (.inl (.inl (some 4,1)),3),
   (.inl (.inl (some 4,2)),1),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,2))),3),
   (.inl (.inr (.inl (some 1,0))),4),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 2,0))),1),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 3,1))),3),
   (.inl (.inr (.inl (some 4,2))),1),
   (.inl (.inr (.inr (0,1))),2),
   (.inl (.inr (.inr (0,4))),3),
   (.inr (.inr 0),5)]

lemma v1_0 : Pi.single (.inr 0 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert1_0 (by decide) (by decide) (by decide)

def cert1_1 : Certificate 2 :=
  [(.inl (.inl (some 0,0)),2),
   (.inl (.inl (some 2,0)),3),
   (.inl (.inl (some 4,2)),5),
   (.inl (.inl (none,1)),5),
   (.inl (.inr (.inl (some 0,0))),3),
   (.inl (.inr (.inl (some 1,0))),1),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 1,2))),2),
   (.inl (.inr (.inl (some 2,0))),1),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 3,1))),2),
   (.inl (.inr (.inl (some 3,2))),3),
   (.inl (.inr (.inr (0,0))),3),
   (.inl (.inr (.inr (0,2))),2),
   (.inr (.inr 1),5)]

lemma v1_1 : Pi.single (.inr 1 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert1_1 (by decide) (by decide) (by decide)

def cert1_2 : Certificate 2 :=
  [(.inl (.inl (some 0,2)),2),
   (.inl (.inl (some 1,1)),3),
   (.inl (.inl (some 4,1)),2),
   (.inl (.inl (some 4,2)),3),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,0))),2),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 2,1))),3),
   (.inl (.inr (.inl (some 2,2))),2),
   (.inl (.inr (.inl (some 3,0))),3),
   (.inl (.inr (.inl (some 3,2))),2),
   (.inl (.inr (.inr (0,0))),3),
   (.inl (.inr (.inr (0,1))),2),
   (.inr (.inr 2),5)]

lemma v1_2 : Pi.single (.inr 2 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert1_2 (by decide) (by decide) (by decide)

def cert1_3 : Certificate 2 :=
  [(.inl (.inl (some 1,1)),4),
   (.inl (.inl (some 2,2)),1),
   (.inl (.inl (some 3,1)),1),
   (.inl (.inl (some 4,2)),4),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,1))),3),
   (.inl (.inr (.inl (some 0,2))),2),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 2,0))),2),
   (.inl (.inr (.inl (some 2,2))),2),
   (.inl (.inr (.inl (some 3,0))),2),
   (.inl (.inr (.inl (some 3,1))),2),
   (.inl (.inr (.inl (some 4,0))),1),
   (.inl (.inr (.inr (0,1))),1),
   (.inl (.inr (.inr (0,2))),1),
   (.inl (.inr (.inr (0,4))),3),
   (.inr (.inr 3),5)]

lemma v1_3 : Pi.single (.inr 3 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert1_3 (by decide) (by decide) (by decide)

def cert1_4 : Certificate 2 :=
  [(.inl (.inl (some 2,2)),4),
   (.inl (.inl (some 3,1)),1),
   (.inl (.inl (some 3,2)),1),
   (.inl (.inl (some 4,1)),4),
   (.inl (.inl (none,0)),5),
   (.inl (.inr (.inl (some 0,1))),3),
   (.inl (.inr (.inl (some 0,2))),2),
   (.inl (.inr (.inl (some 1,0))),3),
   (.inl (.inr (.inl (some 1,2))),2),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 3,0))),2),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 4,1))),1),
   (.inl (.inr (.inr (0,2))),5),
   (.inr (.inr 4),5)]

lemma v1_4 : Pi.single (.inr 4 : PairB 2) 1 ∈ projection (3:T 2) :=
  certificate_vertex _ _ 5 cert1_4 (by decide) (by decide) (by decide)

theorem whole : projection (3:T 2) = simplex 2 := by
  apply all_simplex
  intro e
  have all : ∀ a : PairB 2, a = .inl 0 ∨ a = .inl 1 ∨ a = .inl 2 ∨ a = .inl 3 ∨ a = .inl 4 ∨ a = .inr 0 ∨ a = .inr 1 ∨ a = .inr 2 ∨ a = .inr 3 ∨ a = .inr 4 := by decide
  rcases all e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v0_0
  · exact v0_1
  · exact v0_2
  · exact v0_3
  · exact v0_4
  · exact v1_0
  · exact v1_1
  · exact v1_2
  · exact v1_3
  · exact v1_4

theorem example_valid : Valid (3:T 2) := by right; constructor <;> decide


end Example2
end Primrose.Pruning
