# Which changes could a sensor hide?

Write a and b for the two readings, x and y for the true values. Signed error is reading minus truth. The first error e lies in [l, u], the second f in [m, v]. Their difference f − e lies in [s, t]. Allow every pair satisfying these restrictions.

For a proposed true change q, compute z = b − a − q. The change is possible exactly when both individual intervals are ordered and z belongs to both [s, t] and [m − u, v − l].

To see necessity, subtract the observation equations. The required difference of errors must be z. Its smallest possible value from the separate intervals is m − u and its largest is v − l.

For sufficiency choose e as the larger of l and m − z. It is at most u because l ≤ u and m − u ≤ z. Then f = e + z lies between m and v because m ≤ v and z ≤ v − l. Take x = a − e and y = b − f.

In a simulated example the readings are 10 and 10.6. The individual error ranges are [−0.2, 0.3] and [−0.1, 0.4]. The change in error lies in [−0.2, 0.15]. The true change ranges from 0.45 to 0.80. A change of 0.44 would require the error to increase by 0.16.
