module
/-
  # Checking Prime Certificates File 1

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
public import AKS.PrimeGap.Certs.C0
public import AKS.PrimeGap.Certs.C1

@[expose] public section

namespace PrimeGap

theorem certs1_ok : walk (before basePrimes [certs0]) certs1 = true := by decide +kernel

end PrimeGap

end
