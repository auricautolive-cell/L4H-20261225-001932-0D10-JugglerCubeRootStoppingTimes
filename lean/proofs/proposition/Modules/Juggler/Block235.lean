import Juggler.Descent

namespace Juggler.Block235

private theorem checked1 : oddBlock 11 1925121 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1927169 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1929217 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1931265 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1925121 ≤ i) (hi : i < 1933313) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1929217
  ·
    by_cases cut1_2 : i < 1927169
    ·
      exact oddBlockSound 11 1925121 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1927169 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1931265
    ·
      exact oddBlockSound 11 1929217 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1931265 checked4 i (by omega) (by omega)

end Juggler.Block235
