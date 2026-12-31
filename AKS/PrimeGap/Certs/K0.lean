module
/-
  # Checking Prime Certificates File 0

  A separate module per file, so the kernel checks all files in parallel.
-/

public import AKS.PrimeGap.Certs.Base
public import AKS.PrimeGap.Certs.C0

@[expose] public section

namespace PrimeGap

theorem certs0_ok : walk (before basePrimes []) certs0 = true := by decide +kernel

end PrimeGap

end
