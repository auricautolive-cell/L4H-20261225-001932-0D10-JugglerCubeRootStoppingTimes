import Juggler.Descent

namespace Juggler.Block215

private theorem checked1 : oddBlock 11 1761281 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1763329 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1765377 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1767425 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1761281 ≤ i) (hi : i < 1769473) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1765377
  ·
    by_cases cut1_2 : i < 1763329
    ·
      exact oddBlockSound 11 1761281 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1763329 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1767425
    ·
      exact oddBlockSound 11 1765377 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1767425 checked4 i (by omega) (by omega)

end Juggler.Block215
