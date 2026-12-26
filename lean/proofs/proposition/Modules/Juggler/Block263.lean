import Juggler.Descent

namespace Juggler.Block263

private theorem checked1 : oddBlock 11 2154497 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2156545 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2158593 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2160641 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2154497 ≤ i) (hi : i < 2162689) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2158593
  ·
    by_cases cut1_2 : i < 2156545
    ·
      exact oddBlockSound 11 2154497 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2156545 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2160641
    ·
      exact oddBlockSound 11 2158593 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2160641 checked4 i (by omega) (by omega)

end Juggler.Block263
