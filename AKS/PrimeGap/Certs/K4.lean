module
/-
  # Checking Prime Certificates File 4

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
public import AKS.PrimeGap.Certs.C0
public import AKS.PrimeGap.Certs.C1
public import AKS.PrimeGap.Certs.C2
public import AKS.PrimeGap.Certs.C3
public import AKS.PrimeGap.Certs.C4

@[expose] public section

namespace PrimeGap

theorem certs4_ok : walk (before basePrimes [certs3, certs2, certs1, certs0]) certs4 = true := by decide +kernel

end PrimeGap

end
