import Juggler.Descent

namespace Juggler.Block400

private theorem checked1 : oddBlock 11 3276801 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3278849 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3280897 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3282945 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3276801 ≤ i) (hi : i < 3284993) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3280897
  ·
    by_cases cut1_2 : i < 3278849
    ·
      exact oddBlockSound 11 3276801 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3278849 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3282945
    ·
      exact oddBlockSound 11 3280897 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3282945 checked4 i (by omega) (by omega)

end Juggler.Block400
