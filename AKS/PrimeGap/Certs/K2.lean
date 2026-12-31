module
/-
  # Checking Prime Certificates File 2

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
public import AKS.PrimeGap.Certs.C0
public import AKS.PrimeGap.Certs.C1
public import AKS.PrimeGap.Certs.C2

@[expose] public section

namespace PrimeGap

theorem certs2_ok : walk (before basePrimes [certs1, certs0]) certs2 = true := by decide +kernel

end PrimeGap

end
