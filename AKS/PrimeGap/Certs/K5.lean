module
/-
  # Checking Prime Certificates File 5

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
public import AKS.PrimeGap.Certs.C0
public import AKS.PrimeGap.Certs.C1
public import AKS.PrimeGap.Certs.C2
public import AKS.PrimeGap.Certs.C3
public import AKS.PrimeGap.Certs.C4
public import AKS.PrimeGap.Certs.C5

@[expose] public section

namespace PrimeGap

theorem certs5_ok : walk (before basePrimes [certs4, certs3, certs2, certs1, certs0]) certs5 = true := by decide +kernel

end PrimeGap

end
