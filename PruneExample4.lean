module

public import PruneCertificates

@[expose] public section

/-! All 18 simplex vertices at r = 4. Sparse witnesses from ProjectionWitnesses.py.
Each integer margin and row prescription is verified by kernel reduction. -/
namespace Primrose.Pruning
namespace Example4

def cert0_0 : Certificate 4 :=
  [(.inl (.inl (some 0,4)),9),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 1,3))),2),
   (.inl (.inr (.inl (some 1,4))),7),
   (.inl (.inr (.inl (some 2,0))),1),
   (.inl (.inr (.inl (some 2,2))),6),
   (.inl (.inr (.inl (some 2,4))),2),
   (.inl (.inr (.inl (some 3,0))),1),
   (.inl (.inr (.inl (some 3,1))),5),
   (.inl (.inr (.inl (some 3,3))),3),
   (.inl (.inr (.inl (some 4,1))),2),
   (.inl (.inr (.inl (some 4,2))),3),
   (.inl (.inr (.inl (some 4,3))),4),
   (.inl (.inr (.inl (some 5,0))),7),
   (.inl (.inr (.inl (some 5,1))),2),
   (.inl (.inr (.inr (0,4))),7),
   (.inl (.inr (.inr (0,5))),2),
   (.inl (.inr (.inr (1,2))),2),
   (.inl (.inr (.inr (1,3))),2),
   (.inl (.inr (.inr (1,7))),5),
   (.inl (.inr (.inr (2,1))),5),
   (.inl (.inr (.inr (2,5))),4),
   (.inr (.inl 0),9)]

lemma v0_0 : Pi.single (.inl 0 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_0 (by decide) (by decide) (by decide)

def cert0_1 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),2),
   (.inl (.inl (some 0,3)),5),
   (.inl (.inl (some 0,4)),2),
   (.inl (.inl (some 6,3)),2),
   (.inl (.inl (some 6,4)),7),
   (.inl (.inl (some 7,2)),7),
   (.inl (.inl (some 7,3)),2),
   (.inl (.inl (some 8,0)),9),
   (.inl (.inl (none,1)),9),
   (.inl (.inr (.inl (some 1,0))),1),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,2))),2),
   (.inl (.inr (.inl (some 1,4))),5),
   (.inl (.inr (.inl (some 2,0))),2),
   (.inl (.inr (.inl (some 2,2))),7),
   (.inl (.inr (.inl (some 3,0))),4),
   (.inl (.inr (.inl (some 3,3))),1),
   (.inl (.inr (.inl (some 3,4))),4),
   (.inl (.inr (.inl (some 4,0))),1),
   (.inl (.inr (.inl (some 4,3))),8),
   (.inl (.inr (.inl (some 5,0))),1),
   (.inl (.inr (.inl (some 5,1))),8),
   (.inl (.inr (.inr (0,5))),2),
   (.inl (.inr (.inr (0,6))),7),
   (.inl (.inr (.inr (1,2))),4),
   (.inl (.inr (.inr (1,3))),2),
   (.inl (.inr (.inr (1,5))),3),
   (.inl (.inr (.inr (2,0))),3),
   (.inl (.inr (.inr (2,3))),6),
   (.inr (.inl 1),9)]

lemma v0_1 : Pi.single (.inl 1 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_1 (by decide) (by decide) (by decide)

def cert0_2 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),6),
   (.inl (.inl (some 0,4)),3),
   (.inl (.inl (some 1,2)),3),
   (.inl (.inl (some 1,4)),5),
   (.inl (.inl (some 4,4)),1),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 1,0))),1),
   (.inl (.inr (.inl (some 2,0))),4),
   (.inl (.inr (.inl (some 2,3))),2),
   (.inl (.inr (.inl (some 2,4))),3),
   (.inl (.inr (.inl (some 3,3))),3),
   (.inl (.inr (.inl (some 3,4))),6),
   (.inl (.inr (.inl (some 4,0))),4),
   (.inl (.inr (.inl (some 4,3))),4),
   (.inl (.inr (.inl (some 5,2))),9),
   (.inl (.inr (.inl (some 6,1))),9),
   (.inl (.inr (.inr (0,4))),2),
   (.inl (.inr (.inr (0,6))),3),
   (.inl (.inr (.inr (0,7))),4),
   (.inl (.inr (.inr (1,4))),3),
   (.inl (.inr (.inr (1,8))),6),
   (.inl (.inr (.inr (2,0))),1),
   (.inl (.inr (.inr (2,1))),6),
   (.inl (.inr (.inr (2,6))),2),
   (.inr (.inl 2),9)]

lemma v0_2 : Pi.single (.inl 2 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_2 (by decide) (by decide) (by decide)

def cert0_3 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),1),
   (.inl (.inl (some 0,4)),8),
   (.inl (.inl (some 1,1)),1),
   (.inl (.inl (some 1,2)),6),
   (.inl (.inl (some 1,3)),1),
   (.inl (.inl (some 1,4)),1),
   (.inl (.inl (some 7,2)),1),
   (.inl (.inl (some 7,3)),8),
   (.inl (.inl (some 8,1)),8),
   (.inl (.inl (some 8,2)),1),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 2,4))),9),
   (.inl (.inr (.inl (some 3,3))),9),
   (.inl (.inr (.inl (some 4,2))),9),
   (.inl (.inr (.inl (some 5,1))),9),
   (.inl (.inr (.inl (some 6,0))),9),
   (.inl (.inr (.inr (0,0))),2),
   (.inl (.inr (.inr (0,5))),3),
   (.inl (.inr (.inr (0,7))),4),
   (.inl (.inr (.inr (1,5))),4),
   (.inl (.inr (.inr (1,7))),5),
   (.inl (.inr (.inr (2,0))),7),
   (.inl (.inr (.inr (2,5))),2),
   (.inr (.inl 3),9)]

lemma v0_3 : Pi.single (.inl 3 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_3 (by decide) (by decide) (by decide)

def cert0_4 : Certificate 4 :=
  [(.inl (.inl (some 1,3)),6),
   (.inl (.inl (some 2,3)),3),
   (.inl (.inl (some 6,1)),9),
   (.inl (.inl (some 7,4)),9),
   (.inl (.inl (some 8,2)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 0,2))),2),
   (.inl (.inr (.inl (some 0,3))),7),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,3))),2),
   (.inl (.inr (.inl (some 2,1))),5),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 3,4))),9),
   (.inl (.inr (.inl (some 4,1))),3),
   (.inl (.inr (.inl (some 4,2))),6),
   (.inl (.inr (.inl (some 5,0))),9),
   (.inl (.inr (.inr (0,5))),4),
   (.inl (.inr (.inr (0,6))),1),
   (.inl (.inr (.inr (0,7))),4),
   (.inl (.inr (.inr (1,5))),2),
   (.inl (.inr (.inr (1,8))),7),
   (.inl (.inr (.inr (2,1))),5),
   (.inl (.inr (.inr (2,2))),2),
   (.inl (.inr (.inr (2,6))),2),
   (.inr (.inl 4),9)]

lemma v0_4 : Pi.single (.inl 4 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_4 (by decide) (by decide) (by decide)

def cert0_5 : Certificate 4 :=
  [(.inl (.inl (some 0,3)),3),
   (.inl (.inl (some 2,3)),6),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,4)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 0,0))),2),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 0,2))),3),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,4))),8),
   (.inl (.inr (.inl (some 2,1))),3),
   (.inl (.inr (.inl (some 3,1))),2),
   (.inl (.inr (.inl (some 3,3))),6),
   (.inl (.inr (.inl (some 3,4))),1),
   (.inl (.inr (.inl (some 4,2))),6),
   (.inl (.inr (.inl (some 4,3))),3),
   (.inl (.inr (.inl (some 5,0))),7),
   (.inl (.inr (.inl (some 5,1))),2),
   (.inl (.inr (.inr (0,0))),7),
   (.inl (.inr (.inr (0,6))),1),
   (.inl (.inr (.inr (0,7))),1),
   (.inl (.inr (.inr (1,4))),7),
   (.inl (.inr (.inr (1,7))),2),
   (.inl (.inr (.inr (2,1))),6),
   (.inl (.inr (.inr (2,2))),1),
   (.inl (.inr (.inr (2,3))),2),
   (.inr (.inl 5),9)]

lemma v0_5 : Pi.single (.inl 5 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_5 (by decide) (by decide) (by decide)

def cert0_6 : Certificate 4 :=
  [(.inl (.inl (some 1,4)),5),
   (.inl (.inl (some 3,4)),4),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 0,0))),4),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 0,2))),4),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 1,4))),2),
   (.inl (.inr (.inl (some 2,2))),4),
   (.inl (.inr (.inl (some 2,4))),5),
   (.inl (.inr (.inl (some 3,0))),3),
   (.inl (.inr (.inl (some 3,4))),2),
   (.inl (.inr (.inl (some 4,3))),9),
   (.inl (.inr (.inl (some 5,0))),2),
   (.inl (.inr (.inl (some 5,1))),7),
   (.inl (.inr (.inr (0,0))),5),
   (.inl (.inr (.inr (0,5))),4),
   (.inl (.inr (.inr (1,3))),5),
   (.inl (.inr (.inr (1,4))),2),
   (.inl (.inr (.inr (1,5))),2),
   (.inl (.inr (.inr (2,2))),7),
   (.inl (.inr (.inr (2,3))),2),
   (.inr (.inl 6),9)]

lemma v0_6 : Pi.single (.inl 6 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_6 (by decide) (by decide) (by decide)

def cert0_7 : Certificate 4 :=
  [(.inl (.inl (some 0,4)),2),
   (.inl (.inl (some 1,4)),4),
   (.inl (.inl (some 3,4)),3),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 0,1))),6),
   (.inl (.inr (.inl (some 0,3))),1),
   (.inl (.inr (.inl (some 1,1))),3),
   (.inl (.inr (.inl (some 1,3))),1),
   (.inl (.inr (.inl (some 1,4))),1),
   (.inl (.inr (.inl (some 2,3))),1),
   (.inl (.inr (.inl (some 2,4))),8),
   (.inl (.inr (.inl (some 3,3))),6),
   (.inl (.inr (.inl (some 4,2))),9),
   (.inl (.inr (.inl (some 5,0))),9),
   (.inl (.inr (.inr (0,0))),2),
   (.inl (.inr (.inr (0,4))),7),
   (.inl (.inr (.inr (1,2))),2),
   (.inl (.inr (.inr (1,4))),2),
   (.inl (.inr (.inr (1,5))),5),
   (.inl (.inr (.inr (2,2))),5),
   (.inl (.inr (.inr (2,5))),4),
   (.inr (.inl 7),9)]

lemma v0_7 : Pi.single (.inl 7 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_7 (by decide) (by decide) (by decide)

def cert0_8 : Certificate 4 :=
  [(.inl (.inl (some 1,4)),5),
   (.inl (.inl (some 3,4)),4),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 0,2))),8),
   (.inl (.inr (.inl (some 0,4))),1),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 1,4))),3),
   (.inl (.inr (.inl (some 2,0))),8),
   (.inl (.inr (.inl (some 2,4))),1),
   (.inl (.inr (.inl (some 3,1))),1),
   (.inl (.inr (.inl (some 3,4))),4),
   (.inl (.inr (.inl (some 4,3))),9),
   (.inl (.inr (.inl (some 5,0))),1),
   (.inl (.inr (.inl (some 5,1))),8),
   (.inl (.inr (.inr (0,0))),2),
   (.inl (.inr (.inr (0,4))),1),
   (.inl (.inr (.inr (0,5))),6),
   (.inl (.inr (.inr (1,2))),6),
   (.inl (.inr (.inr (1,3))),3),
   (.inl (.inr (.inr (2,0))),2),
   (.inl (.inr (.inr (2,3))),4),
   (.inl (.inr (.inr (2,5))),3),
   (.inr (.inl 8),9)]

lemma v0_8 : Pi.single (.inl 8 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert0_8 (by decide) (by decide) (by decide)

def cert1_0 : Certificate 4 :=
  [(.inl (.inl (some 1,4)),2),
   (.inl (.inl (some 3,4)),1),
   (.inl (.inl (some 6,2)),3),
   (.inl (.inl (some 7,3)),3),
   (.inl (.inl (some 8,1)),3),
   (.inl (.inl (none,0)),3),
   (.inl (.inr (.inl (some 0,0))),1),
   (.inl (.inr (.inl (some 0,3))),1),
   (.inl (.inr (.inl (some 0,4))),1),
   (.inl (.inr (.inl (some 1,4))),1),
   (.inl (.inr (.inl (some 2,2))),2),
   (.inl (.inr (.inl (some 2,4))),1),
   (.inl (.inr (.inl (some 3,1))),2),
   (.inl (.inr (.inl (some 4,2))),1),
   (.inl (.inr (.inl (some 4,3))),2),
   (.inl (.inr (.inl (some 5,0))),2),
   (.inl (.inr (.inl (some 5,1))),1),
   (.inl (.inr (.inr (0,4))),2),
   (.inl (.inr (.inr (0,5))),1),
   (.inl (.inr (.inr (1,2))),1),
   (.inl (.inr (.inr (1,5))),1),
   (.inl (.inr (.inr (1,7))),1),
   (.inl (.inr (.inr (2,1))),2),
   (.inl (.inr (.inr (2,5))),1),
   (.inr (.inr 0),3)]

lemma v1_0 : Pi.single (.inr 0 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 3 cert1_0 (by decide) (by decide) (by decide)

def cert1_1 : Certificate 4 :=
  [(.inl (.inl (some 0,4)),9),
   (.inl (.inl (some 6,2)),9),
   (.inl (.inl (some 7,3)),9),
   (.inl (.inl (some 8,1)),9),
   (.inl (.inl (none,0)),9),
   (.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 1,4))),8),
   (.inl (.inr (.inl (some 2,0))),2),
   (.inl (.inr (.inl (some 2,1))),4),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 2,3))),2),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 3,3))),7),
   (.inl (.inr (.inl (some 3,4))),1),
   (.inl (.inr (.inl (some 4,0))),2),
   (.inl (.inr (.inl (some 4,2))),7),
   (.inl (.inr (.inl (some 5,0))),5),
   (.inl (.inr (.inl (some 5,1))),4),
   (.inl (.inr (.inr (0,0))),1),
   (.inl (.inr (.inr (0,4))),3),
   (.inl (.inr (.inr (0,5))),5),
   (.inl (.inr (.inr (1,2))),1),
   (.inl (.inr (.inr (1,3))),4),
   (.inl (.inr (.inr (1,7))),4),
   (.inl (.inr (.inr (2,0))),5),
   (.inl (.inr (.inr (2,5))),4),
   (.inr (.inr 1),9)]

lemma v1_1 : Pi.single (.inr 1 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 9 cert1_1 (by decide) (by decide) (by decide)

def cert1_2 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),1),
   (.inl (.inl (some 0,4)),1),
   (.inl (.inl (some 1,3)),1),
   (.inl (.inl (some 6,3)),1),
   (.inl (.inl (some 6,4)),2),
   (.inl (.inl (some 7,2)),2),
   (.inl (.inl (some 7,3)),1),
   (.inl (.inl (some 8,0)),3),
   (.inl (.inl (none,1)),3),
   (.inl (.inr (.inl (some 0,4))),1),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 2,0))),1),
   (.inl (.inr (.inl (some 2,2))),1),
   (.inl (.inr (.inl (some 2,3))),1),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 3,4))),2),
   (.inl (.inr (.inl (some 4,2))),1),
   (.inl (.inr (.inl (some 4,3))),2),
   (.inl (.inr (.inl (some 5,0))),2),
   (.inl (.inr (.inl (some 5,1))),1),
   (.inl (.inr (.inr (0,4))),2),
   (.inl (.inr (.inr (0,6))),1),
   (.inl (.inr (.inr (1,5))),3),
   (.inl (.inr (.inr (2,1))),3),
   (.inr (.inr 2),3)]

lemma v1_2 : Pi.single (.inr 2 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 3 cert1_2 (by decide) (by decide) (by decide)

def cert1_3 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),2),
   (.inl (.inl (some 0,4)),1),
   (.inl (.inl (some 1,2)),1),
   (.inl (.inl (some 1,4)),2),
   (.inl (.inl (some 7,3)),3),
   (.inl (.inl (some 8,1)),3),
   (.inl (.inl (none,0)),3),
   (.inl (.inr (.inl (some 2,2))),2),
   (.inl (.inr (.inl (some 2,4))),1),
   (.inl (.inr (.inl (some 3,1))),1),
   (.inl (.inr (.inl (some 3,4))),2),
   (.inl (.inr (.inl (some 4,3))),3),
   (.inl (.inr (.inl (some 5,1))),2),
   (.inl (.inr (.inl (some 5,2))),1),
   (.inl (.inr (.inl (some 6,0))),3),
   (.inl (.inr (.inr (0,1))),1),
   (.inl (.inr (.inr (0,5))),1),
   (.inl (.inr (.inr (0,6))),1),
   (.inl (.inr (.inr (1,4))),1),
   (.inl (.inr (.inr (1,5))),1),
   (.inl (.inr (.inr (1,8))),1),
   (.inl (.inr (.inr (2,0))),1),
   (.inl (.inr (.inr (2,1))),1),
   (.inl (.inr (.inr (2,6))),1),
   (.inr (.inr 3),3)]

lemma v1_3 : Pi.single (.inr 3 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 3 cert1_3 (by decide) (by decide) (by decide)

def cert1_4 : Certificate 4 :=
  [(.inl (.inl (some 0,2)),1),
   (.inl (.inl (some 0,3)),1),
   (.inl (.inl (some 1,4)),1),
   (.inl (.inl (some 3,4)),2),
   (.inl (.inl (some 4,1)),1),
   (.inl (.inl (some 7,2)),1),
   (.inl (.inl (some 7,3)),2),
   (.inl (.inl (some 8,1)),2),
   (.inl (.inl (some 8,2)),1),
   (.inl (.inl (none,0)),3),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 1,1))),2),
   (.inl (.inr (.inl (some 2,4))),3),
   (.inl (.inr (.inl (some 3,3))),1),
   (.inl (.inr (.inl (some 4,3))),2),
   (.inl (.inr (.inl (some 5,2))),3),
   (.inl (.inr (.inl (some 6,0))),3),
   (.inl (.inr (.inr (0,6))),3),
   (.inl (.inr (.inr (1,3))),2),
   (.inl (.inr (.inr (1,7))),1),
   (.inl (.inr (.inr (2,0))),2),
   (.inl (.inr (.inr (2,3))),1),
   (.inr (.inr 4),3)]

lemma v1_4 : Pi.single (.inr 4 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 3 cert1_4 (by decide) (by decide) (by decide)

def cert1_5 : Certificate 4 :=
  [(.inl (.inl (some 0,3)),3),
   (.inl (.inl (some 1,3)),3),
   (.inl (.inl (some 2,1)),2),
   (.inl (.inl (some 6,1)),4),
   (.inl (.inl (some 7,4)),6),
   (.inl (.inl (some 8,2)),6),
   (.inl (.inl (none,0)),6),
   (.inl (.inr (.inl (some 0,1))),1),
   (.inl (.inr (.inl (some 0,3))),2),
   (.inl (.inr (.inl (some 1,0))),3),
   (.inl (.inr (.inl (some 2,3))),1),
   (.inl (.inr (.inl (some 2,4))),3),
   (.inl (.inr (.inl (some 3,3))),3),
   (.inl (.inr (.inl (some 3,4))),3),
   (.inl (.inr (.inl (some 4,2))),6),
   (.inl (.inr (.inl (some 5,0))),1),
   (.inl (.inr (.inl (some 5,1))),5),
   (.inl (.inr (.inl (some 6,0))),2),
   (.inl (.inr (.inr (0,0))),1),
   (.inl (.inr (.inr (0,1))),3),
   (.inl (.inr (.inr (0,7))),2),
   (.inl (.inr (.inr (1,3))),1),
   (.inl (.inr (.inr (1,4))),1),
   (.inl (.inr (.inr (1,7))),1),
   (.inl (.inr (.inr (1,8))),3),
   (.inl (.inr (.inr (2,2))),2),
   (.inl (.inr (.inr (2,3))),4),
   (.inr (.inr 5),6)]

lemma v1_5 : Pi.single (.inr 5 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 6 cert1_5 (by decide) (by decide) (by decide)

def cert1_6 : Certificate 4 :=
  [(.inl (.inl (some 2,3)),2),
   (.inl (.inl (some 4,3)),4),
   (.inl (.inl (some 6,2)),6),
   (.inl (.inl (some 7,4)),6),
   (.inl (.inl (some 8,1)),6),
   (.inl (.inl (none,0)),6),
   (.inl (.inr (.inl (some 0,2))),1),
   (.inl (.inr (.inl (some 0,3))),5),
   (.inl (.inr (.inl (some 1,1))),3),
   (.inl (.inr (.inl (some 1,2))),1),
   (.inl (.inr (.inl (some 1,3))),1),
   (.inl (.inr (.inl (some 1,4))),1),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 2,2))),3),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 3,4))),5),
   (.inl (.inr (.inl (some 4,1))),2),
   (.inl (.inr (.inl (some 5,0))),6),
   (.inl (.inr (.inr (0,5))),2),
   (.inl (.inr (.inr (0,7))),4),
   (.inl (.inr (.inr (1,4))),6),
   (.inl (.inr (.inr (2,1))),4),
   (.inl (.inr (.inr (2,5))),2),
   (.inr (.inr 6),6)]

lemma v1_6 : Pi.single (.inr 6 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 6 cert1_6 (by decide) (by decide) (by decide)

def cert1_7 : Certificate 4 :=
  [(.inl (.inl (some 0,4)),4),
   (.inl (.inl (some 1,4)),3),
   (.inl (.inl (some 3,4)),5),
   (.inl (.inl (some 6,2)),12),
   (.inl (.inl (some 7,3)),12),
   (.inl (.inl (some 8,1)),12),
   (.inl (.inl (none,0)),12),
   (.inl (.inr (.inl (some 0,3))),8),
   (.inl (.inr (.inl (some 1,1))),5),
   (.inl (.inr (.inl (some 1,3))),4),
   (.inl (.inr (.inl (some 2,0))),2),
   (.inl (.inr (.inl (some 2,2))),6),
   (.inl (.inr (.inl (some 2,4))),4),
   (.inl (.inr (.inl (some 3,4))),7),
   (.inl (.inr (.inl (some 4,0))),5),
   (.inl (.inr (.inl (some 4,2))),6),
   (.inl (.inr (.inl (some 4,4))),1),
   (.inl (.inr (.inl (some 5,0))),5),
   (.inl (.inr (.inl (some 5,1))),7),
   (.inl (.inr (.inr (0,0))),5),
   (.inl (.inr (.inr (0,5))),3),
   (.inl (.inr (.inr (0,6))),4),
   (.inl (.inr (.inr (1,3))),5),
   (.inl (.inr (.inr (1,5))),7),
   (.inl (.inr (.inr (2,1))),4),
   (.inl (.inr (.inr (2,2))),4),
   (.inl (.inr (.inr (2,3))),2),
   (.inl (.inr (.inr (2,5))),2),
   (.inr (.inr 7),12)]

lemma v1_7 : Pi.single (.inr 7 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 12 cert1_7 (by decide) (by decide) (by decide)

def cert1_8 : Certificate 4 :=
  [(.inl (.inl (some 1,4)),2),
   (.inl (.inl (some 3,4)),1),
   (.inl (.inl (some 6,2)),3),
   (.inl (.inl (some 7,3)),3),
   (.inl (.inl (some 8,1)),3),
   (.inl (.inl (none,0)),3),
   (.inl (.inr (.inl (some 0,1))),2),
   (.inl (.inr (.inl (some 0,3))),1),
   (.inl (.inr (.inl (some 1,3))),1),
   (.inl (.inr (.inl (some 2,1))),1),
   (.inl (.inr (.inl (some 2,4))),2),
   (.inl (.inr (.inl (some 3,2))),1),
   (.inl (.inr (.inl (some 3,4))),1),
   (.inl (.inr (.inl (some 4,2))),2),
   (.inl (.inr (.inl (some 4,3))),1),
   (.inl (.inr (.inl (some 5,0))),3),
   (.inl (.inr (.inr (0,4))),2),
   (.inl (.inr (.inr (0,6))),1),
   (.inl (.inr (.inr (1,2))),1),
   (.inl (.inr (.inr (1,4))),1),
   (.inl (.inr (.inr (1,5))),1),
   (.inl (.inr (.inr (2,2))),1),
   (.inl (.inr (.inr (2,5))),2),
   (.inr (.inr 8),3)]

lemma v1_8 : Pi.single (.inr 8 : PairB 4) 1 ∈ projection (6:T 4) :=
  certificate_vertex _ _ 3 cert1_8 (by decide) (by decide) (by decide)

theorem whole : projection (6:T 4) = simplex 4 := by
  apply all_simplex
  intro e
  have all : ∀ a : PairB 4, a = .inl 0 ∨ a = .inl 1 ∨ a = .inl 2 ∨ a = .inl 3 ∨ a = .inl 4 ∨ a = .inl 5 ∨ a = .inl 6 ∨ a = .inl 7 ∨ a = .inl 8 ∨ a = .inr 0 ∨ a = .inr 1 ∨ a = .inr 2 ∨ a = .inr 3 ∨ a = .inr 4 ∨ a = .inr 5 ∨ a = .inr 6 ∨ a = .inr 7 ∨ a = .inr 8 := by decide
  rcases all e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v0_0
  · exact v0_1
  · exact v0_2
  · exact v0_3
  · exact v0_4
  · exact v0_5
  · exact v0_6
  · exact v0_7
  · exact v0_8
  · exact v1_0
  · exact v1_1
  · exact v1_2
  · exact v1_3
  · exact v1_4
  · exact v1_5
  · exact v1_6
  · exact v1_7
  · exact v1_8

theorem example_valid : Valid (6:T 4) := by right; constructor <;> decide


end Example4
end Primrose.Pruning
