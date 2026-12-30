namespace MinMod9

/-- Fixed-point scaling constants matching `cert_r2_exact.cpp`, `verify_r2_exact.py`,
`audit_cert_minimal.py`, and `VerifyCert.lean` (zero Mathlib dependency). -/
def SCALE_NAT : Nat := 10 ^ 12
def SCALE_C3_NAT : Nat := 10 ^ 18
def C3_RATIO_NAT : Nat := 10 ^ 6

/-- Integer upward-rounded division `⌈num / den⌉` for natural numbers. -/
def ceilDivNat (num den : Nat) : Nat :=
  (num + den - 1) / den

/-- Integer downward-rounded division `⌊num / den⌋` for natural numbers. -/
def floorDivNat (num den : Nat) : Nat :=
  num / den

/-- Upward-rounded fixed-point multiplication at scale `SCALE_NAT = 10^12`. -/
def mulUpNat (a b : Nat) : Nat :=
  ceilDivNat (a * b) SCALE_NAT

/-- Exact integer representation of `max(0, 1 - V_next(1))` at scale `SCALE_NAT = 10^12`. -/
def multLpNat (v0 : Nat) : Nat :=
  if v0 < SCALE_NAT then SCALE_NAT - v0 else 0

end MinMod9
