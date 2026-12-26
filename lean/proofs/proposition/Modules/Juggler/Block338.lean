import Juggler.Descent

namespace Juggler.Block338

private theorem checked1 : oddBlock 11 2768897 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2770945 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2772993 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2775041 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2768897 ≤ i) (hi : i < 2777089) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2772993
  ·
    by_cases cut1_2 : i < 2770945
    ·
      exact oddBlockSound 11 2768897 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2770945 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2775041
    ·
      exact oddBlockSound 11 2772993 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2775041 checked4 i (by omega) (by omega)

end Juggler.Block338
