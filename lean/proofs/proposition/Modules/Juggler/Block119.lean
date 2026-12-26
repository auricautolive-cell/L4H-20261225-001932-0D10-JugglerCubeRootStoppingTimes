import Juggler.Descent

namespace Juggler.Block119

private theorem checked1 : oddBlock 11 974849 = true := by decide +kernel
private theorem checked2 : oddBlock 11 976897 = true := by decide +kernel
private theorem checked3 : oddBlock 11 978945 = true := by decide +kernel
private theorem checked4 : oddBlock 11 980993 = true := by decide +kernel

theorem covered (i : Nat) (lo : 974849 ≤ i) (hi : i < 983041) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 978945
  ·
    by_cases cut1_2 : i < 976897
    ·
      exact oddBlockSound 11 974849 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 976897 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 980993
    ·
      exact oddBlockSound 11 978945 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 980993 checked4 i (by omega) (by omega)

end Juggler.Block119
