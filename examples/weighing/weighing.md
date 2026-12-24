# How much mass was lost?

## 1. Which changes fit a pair of readings?

Let a and b denote readings before and after a process. Write x and y for true values and e and f for signed errors, so a = x + e and b = y + f. Suppose e lies in [l, u], f in [m, v] and f − e in [s, t]. Allow every pair satisfying these bounds. A true change q = y − x is possible exactly when the two individual intervals are ordered and b − a − q belongs to both [s, t] and [m − u, v − l].

## 2. Unequal calibration limits

Consider simulated readings 10 and 10.6. Take the individual intervals [−0.2, 0.3] and [−0.1, 0.4] and a drift interval [−0.2, 0.15]. Section 1 gives the exact change interval [0.45, 0.80].

## 3. Equal error limits

Suppose each absolute error is bounded by r and the absolute difference of errors by d, both nonnegative. Section 1 then gives an interval centered at b − a with half-width equal to the smaller of 2r and d.

## 4. Reporting a loss

Loss means the first true value minus the second. Apply Section 3 with the sign reversed. The center becomes a − b and the half-width stays the same.

## 5. A simulated drying run

The balance reads 8.00 g before drying and 7.65 g after. Assume both errors are at most 0.25 g in magnitude and their difference at most 0.12 g in magnitude. Under the model of Section 1, the loss calculation in Section 4 gives exactly the interval [0.23, 0.47] g. This inference requires the two readings to concern the same sample.
