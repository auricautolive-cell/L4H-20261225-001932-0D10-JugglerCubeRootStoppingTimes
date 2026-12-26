import Juggler.Descent

namespace Juggler.Block344

private theorem checked1 : oddBlock 11 2818049 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2820097 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2822145 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2824193 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2818049 ≤ i) (hi : i < 2826241) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2822145
  ·
    by_cases cut1_2 : i < 2820097
    ·
      exact oddBlockSound 11 2818049 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2820097 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2824193
    ·
      exact oddBlockSound 11 2822145 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2824193 checked4 i (by omega) (by omega)

end Juggler.Block344
