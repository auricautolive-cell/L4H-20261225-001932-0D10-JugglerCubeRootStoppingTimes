import Juggler.Descent

namespace Juggler.Block343

private theorem checked1 : oddBlock 11 2809857 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2811905 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2813953 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2816001 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2809857 ≤ i) (hi : i < 2818049) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2813953
  ·
    by_cases cut1_2 : i < 2811905
    ·
      exact oddBlockSound 11 2809857 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2811905 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2816001
    ·
      exact oddBlockSound 11 2813953 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2816001 checked4 i (by omega) (by omega)

end Juggler.Block343
